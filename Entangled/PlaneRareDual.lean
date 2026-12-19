module

public import Entangled.PlaneRareLine

/-!
# The dual row Hessian of the resolvent

The two matrices A = I − λ Sᵀ S and B = Sᵀ C depend affinely on
the row measure. Differentiating the optimizer W = A⁻¹ B gives the
exact second derivative 2 ⟨A⁻¹ V,V⟩ with V = B' − A' W.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter MoveDual
open scoped Matrix.Norms.Operator Topology

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]

def dualValue (A : Matrix J J ℝ) (B : Matrix J K ℝ) :=
  hsDot (A⁻¹ * B) B

def dualFirst (A : Matrix J J ℝ) (B D : Matrix J K ℝ) (U : Matrix J J ℝ) :=
  let W := A⁻¹ * B
  2 * hsDot W D + hsDot W (U * W)

def dualPure (A : Matrix J J ℝ) (B D : Matrix J K ℝ) (U : Matrix J J ℝ) :=
  let V := D + U * (A⁻¹ * B)
  2 * hsDot (A⁻¹ * V) V

variable {A : ℝ → Matrix J J ℝ} {B : ℝ → Matrix J K ℝ} {U : Matrix J J ℝ}
    {D : Matrix J K ℝ} {x : ℝ}

theorem dual_deriv (ha : HasDerivAt A (-U) x) (hb : HasDerivAt B D x)
    (hu : IsUnit (A x)) (hs : (A x)ᵀ = A x) :
    HasDerivAt (fun s => dualValue (A s) (B s)) (dualFirst (A x) (B x) D U) x := by
  have hh := dot (solve_deriv ha hb hu) hb
  rw [Matrix.neg_mul, sub_neg_eq_add, hsDot_left, transpose_nonsing_inv, hs,
    hsDot_comm, hsDot_add'] at hh
  refine hh.congr_deriv ?_
  unfold dualFirst
  dsimp only
  ring

theorem dual_second (ha : HasDerivAt A (-U) x) (hb : HasDerivAt B D x)
    (hu : IsUnit (A x)) (hs : Uᵀ = U) :
    HasDerivAt (fun s => dualFirst (A s) (B s) D U) (dualPure (A x) (B x) D U) x := by
  have hw := solve_deriv ha hb hu
  rw [Matrix.neg_mul, sub_neg_eq_add] at hw
  have hh := ((dot_fixed hw D).const_mul 2).add (dot hw (left U hw))
  refine hh.congr_deriv ?_
  let W := (A x)⁻¹ * B x
  let V := (A x)⁻¹ * (D + U * W)
  have he : hsDot W (U * V) = hsDot V (U * W) := by
    rw [hsDot_comm, hsDot_left, hs]
  change 2 * hsDot V D + (hsDot V (U * W) + hsDot W (U * V)) =
    2 * hsDot V (D + U * W)
  rw [he, hsDot_add']
  ring

theorem dual_curve (A U : Matrix J J ℝ) (B D : Matrix J K ℝ)
    (hu : IsUnit A) (hs : Aᵀ = A) (hU : Uᵀ = U) :
    (∀ᶠ s in 𝓝 (0:ℝ), IsUnit (A - s • U) ∧
      HasDerivAt (fun t : ℝ => dualValue (A - t • U) (B + t • D))
        (dualFirst (A - s • U) (B + s • D) D U) s) ∧
    HasDerivAt (fun s : ℝ => dualFirst (A - s • U) (B + s • D) D U)
      (dualPure A B D U) 0 := by
  have ha (s : ℝ) : HasDerivAt (fun t : ℝ => A - t • U) (-U) s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const U).const_sub A
  have hb (s : ℝ) : HasDerivAt (fun t : ℝ => B + t • D) D s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const D).const_add B
  have h₀ : IsUnit (A - (0:ℝ) • U) := by simpa using hu
  constructor
  · filter_upwards [(ha 0).continuousAt (Units.isOpen.mem_nhds h₀)] with s h
    exact ⟨h, dual_deriv (ha s) (hb s) h (by rw [transpose_sub, transpose_smul, hs, hU])⟩
  · simpa only [zero_smul, sub_zero, add_zero] using dual_second (ha 0) (hb 0) h₀ hU

variable {I : Type} [Fintype I] [DecidableEq I] {l b : ℝ} {S : Matrix I J ℝ}

theorem dual_unit (hs : small l S) : IsUnit (1 - l • (Sᵀ * S)) := by
  rw [isUnit_iff_isUnit_det, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]
  exact (isUnit_iff_isUnit_det _).mp (unit_of_small hs)

omit [Fintype K] in
theorem dual_opt (C : Matrix I K ℝ) (hu : IsUnit (1 - l • (Sᵀ * S))) :
    (1 - l • (Sᵀ * S))⁻¹ * (Sᵀ * C) = optimizer l S C := by
  rw [← optimizer_action_unit C hu,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hu)]

theorem dual_value (C : Matrix I K ℝ) (hu : IsUnit (1 - l • (Sᵀ * S))) :
    rarePotential l S C = dualValue (1 - l • (Sᵀ * S)) (Sᵀ * C) := by
  rw [rare_eq, dualValue, dual_opt C hu]

theorem dual_lower (hl : 0 ≤ l) (hb : l*b ≤ 1/4) (hop : opSq Sᵀ b)
    (C : Matrix I K ℝ) (d : I → ℝ) :
    2 * energy (Sᵀ * diagonal d * res l S * C) ≤
      dualPure (1 - l • (Sᵀ * S)) (Sᵀ * C) (Sᵀ * diagonal d * C)
        (l • (Sᵀ * diagonal d * S)) := by
  have h := small_of_op hop hl hb
  have hu := dual_unit h
  let V := Sᵀ * diagonal d * res l S * C
  have he : Sᵀ * diagonal d * C + l • (Sᵀ * diagonal d * S) * optimizer l S C = V := by
    unfold V
    rw [Matrix.mul_assoc (Sᵀ * diagonal d), optimizer_eq h, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (Sᵀ * diagonal d)]
  let A := 1 - l • (Sᵀ * S)
  have ha : action l S (A⁻¹ * V) = V := by
    have hh := mul_nonsing_inv_cancel_left A V ((isUnit_iff_isUnit_det _).mp hu)
    simpa only [action, A, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_assoc] using hh
  unfold dualPure
  dsimp only
  rw [dual_opt C hu, he]
  have hb' : l*b ≤ 1 := by linarith
  have hh := action_lower hl hb' hop (A⁻¹ * V)
  rw [ha] at hh
  exact mul_le_mul_of_nonneg_left hh zero_le_two

end Entangled.Spectral.PlaneRare
