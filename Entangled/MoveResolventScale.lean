module

public import Entangled.MoveResolventModel
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Changing orthonormal coordinates in the resolvent

This identifies the fixed-coordinate quadratic form with the original
spectral trace for all positive density ratios in the invertible region.
The argument uses the dual optimizer equation of §4.2.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.MoveDual
open Matrix Real

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq J] in
/-- The diagonalization argument of `Spectral.res_left` in
`MixedResolvent.lean`, extended to all invertible parameters. -/
theorem res_left_unit {l : ℝ} {S : Matrix I J ℝ}
    (hu : IsUnit (1 - l • (S * Sᵀ))) :
    (1 - l • (S * Sᵀ)) * res l S = 1 := by
  let O := rotate S
  have ho : Oᵀ * O = 1 := rotate_left S
  have ho' : O * Oᵀ = 1 := rotate_right S
  have hx : O * (S * Sᵀ) * Oᵀ = diagonal (spectrumOf S) := diag_gram S
  have he : O * (1 - l • (S * Sᵀ)) * Oᵀ =
      diagonal (fun i => 1 - l * spectrumOf S i) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, ho', Matrix.smul_mul,
      hx, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    rfl
  have hU : IsUnit O := ⟨Units.mkOfMulEqOne _ _ ho',rfl⟩
  have hV : IsUnit Oᵀ := ⟨Units.mkOfMulEqOne _ _ ho,rfl⟩
  have hv := (hU.mul hu).mul hV
  rw [he, isUnit_diagonal] at hv
  have ht : diagonal (fun i => 1 - l * spectrumOf S i) * diagonal (invWeight l S) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hv.map (Pi.evalRingHom _ i)).ne_zero
  rw [← he] at ht
  have hy := congrArg (fun M : Matrix I I ℝ => Oᵀ * M * O) ht
  simp only [← Matrix.mul_assoc, ho, Matrix.one_mul, Matrix.mul_one] at hy
  unfold res
  simpa only [O, Matrix.mul_assoc] using hy

omit [Fintype K] [DecidableEq K] in
theorem optimizer_action_unit {l : ℝ} {S : Matrix I J ℝ} (C : Matrix I K ℝ)
    (hu : IsUnit (1 - l • (Sᵀ * S))) :
    (1 - l • (Sᵀ * S)) * optimizer l S C = Sᵀ * C := by
  have hv : IsUnit (1 - l • (S * Sᵀ)) := by
    rw [isUnit_iff_isUnit_det, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]
    exact (isUnit_iff_isUnit_det _).mp hu
  have h := congrArg (fun A : Matrix I I ℝ => Sᵀ * (A * C)) (res_left_unit hv)
  simpa only [optimizer, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_assoc] using h

omit [DecidableEq K] in
private theorem conjugate {l c : ℝ} {S : Matrix I J ℝ} {C : Matrix I K ℝ}
    {A Y : Matrix J J ℝ} {B : Matrix J K ℝ} {T : Matrix K K ℝ}
    (hu : IsUnit A) (hy : IsUnit Y) (hs : Yᵀ = Y) (ht : Tᵀ = T)
    (hA : 1 - l • (Sᵀ * S) = Y * (A * Y))
    (hB : Sᵀ * C = c • (Y * (B * T))) :
    rarePotential l S C = c ^ 2 * quad A B (T * T) := by
  have hv : IsUnit (1 - l • (Sᵀ * S)) := hA.symm ▸ hy.mul (hu.mul hy)
  have he := optimizer_action_unit C hv
  rw [hA, hB, Matrix.mul_assoc Y, Matrix.mul_assoc A] at he
  have hw : Y * optimizer l S C = c • ((A⁻¹ * B) * T) := by
    have hh := congrArg (fun M => Y⁻¹ * M) he
    rw [Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hy),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hy)] at hh
    rw [← nonsing_inv_mul_cancel_left A (Y * optimizer l S C) ((isUnit_iff_isUnit_det _).mp hu), hh,
      Matrix.mul_smul, Matrix.mul_assoc]
  rw [rare_eq, hB, hsDot_smul', ← hs, ← hsDot_left, hw, hsDot_smul,
    hsDot_right, ht, Matrix.mul_assoc, quad, sq, mul_assoc]

/-- Ratio of the normalized distinguished kernel matrices after
reweighting the endpoints and perturbing the three measure groups. -/
def scaledEdge (S : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (P : I → ℝ) (Q : J → ℝ) :=
  diagonal (fun i => √(a i * P i)) * S * diagonal (fun j => √(Q j / b j))

/-- The factor on the ordinary row carries the inverse mass ratio.
The product column changes only in the measure direction. -/
def scaledBlock (C : Matrix I K ℝ) (η : ℝ) (a : I → ℝ) (P : I → ℝ) (H : K → ℝ) :=
  (√η)⁻¹ • (diagonal (fun i => √(P i / a i)) * C * diagonal (fun k => √(H k)))

theorem scale (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    {η : ℝ} {a P : I → ℝ} {b Q : J → ℝ} {H : K → ℝ}
    (hη : 0 < η) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hP : ∀ i, 0 < P i) (hQ : ∀ j, 0 < Q j) (hH : ∀ k, 0 < H k)
    (hu : IsUnit (normal l S (a*P) (b/Q))) :
    η * rarePotential l (scaledEdge S a b P Q) (scaledBlock C η a P H) =
      quad (normal l S (a*P) (b/Q)) (Sᵀ * (diagonal P * C)) (diagonal H) := by
  let X := diagonal (fun i => √(a i * P i))
  let Y := diagonal (fun j => √(Q j / b j))
  let Z := diagonal (fun i => √(P i / a i))
  let T := diagonal (fun k => √(H k))
  have hX : X * X = diagonal (a * P) := by
    unfold X
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by
      rw [← sq, sq_sqrt (mul_pos (ha i) (hP i)).le]; rfl)
  have hZ : X * Z = diagonal P := by
    unfold X Z
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    rw [← Real.sqrt_mul (mul_pos (ha i) (hP i)).le,
      show a i * P i * (P i / a i) = P i ^ 2 by have := ha i; field_simp, sqrt_sq (hP i).le]
  have hY : Y * (diagonal (b / Q) * Y) = 1 := by
    unfold Y
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun j => ?_)
    rw [Pi.div_apply, mul_left_comm, ← sq, sq_sqrt (div_pos (hQ j) (hb j)).le]
    have := hQ j
    have := hb j
    field_simp
  have hT : T * T = diagonal H := by
    unfold T
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun k => by rw [← sq, sq_sqrt (hH k).le])
  have hy : IsUnit Y := ⟨Units.mkOfMulEqOne _ _ hY, rfl⟩
  have hA : 1 - l • ((scaledEdge S a b P Q)ᵀ * scaledEdge S a b P Q) =
      Y * (normal l S (a*P) (b/Q) * Y) := by
    change 1 - l • ((X * S * Y)ᵀ * (X * S * Y)) = _
    rw [normal, Matrix.sub_mul, Matrix.mul_sub, hY, ← hX, transpose_mul,
      transpose_mul, show Yᵀ = Y from diagonal_transpose _, show Xᵀ = X from diagonal_transpose _]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hB : (scaledEdge S a b P Q)ᵀ * scaledBlock C η a P H =
      (√η)⁻¹ • (Y * ((Sᵀ * (diagonal P * C)) * T)) := by
    change (X * S * Y)ᵀ * ((√η)⁻¹ • (Z * C * T)) = _
    rw [← hZ, transpose_mul, transpose_mul, show Yᵀ = Y from diagonal_transpose _,
      show Xᵀ = X from diagonal_transpose _]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [conjugate hu hy (show Yᵀ = Y from diagonal_transpose _)
    (show Tᵀ = T from diagonal_transpose _) hA hB, hT, inv_pow, sq_sqrt hη.le,
    ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]

end Entangled.Spectral.MoveDual
