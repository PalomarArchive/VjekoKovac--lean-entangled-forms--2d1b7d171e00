module

public import Entangled.MoveResolventScale
public import Entangled.MoveTraceStar
public import Entangled.MixedRareHessian

/-!
# Resolvent differentiation in a fixed mass array

The spectral resolvent agrees with the ring inverse near each small
Gram matrix. The resulting smoothness is local and is valid also at
multiple eigenvalues. The notation P here is X (1 − λ X)⁻¹.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter MoveDual
open scoped Matrix.Norms.Operator Topology

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    {l : ℝ} {S : Matrix I J ℝ}

def R (l : ℝ) (X : Matrix I I ℝ) := (1 - l • X)⁻¹

def P (l : ℝ) (X : Matrix I I ℝ) := X * R l X

theorem unit_of_small (hs : small l S) : IsUnit (1 - l • (S * Sᵀ)) :=
  ⟨Units.mkOfMulEqOne _ _ (res_left hs), rfl⟩

theorem R_gram (h : IsUnit (1 - l • (S * Sᵀ))) :
    R l (S * Sᵀ) = res l S :=
  Matrix.inv_eq_right_inv (res_left_unit h)

theorem P_gram (h : IsUnit (1 - l • (S * Sᵀ))) :
    P l (S * Sᵀ) = resProduct l S := by
  rw [P, R_gram h, resProduct]

theorem R_eq {X : Matrix I I ℝ} (h : IsUnit (1 - l • X)) :
    1 + l • P l X = R l X := by
  have he : (1 - l • X) * R l X = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at he
  exact (sub_eq_iff_eq_add.mp he).symm

section Smooth

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {x : T}

omit [DecidableEq I] in
theorem matrix_smooth {F : T → Matrix I J ℝ}
    (hf : ∀ i j, ContDiffAt ℝ 2 (fun y => F y i j) x) :
    ContDiffAt ℝ 2 F x := by
  let L : (I → J → ℝ) →L[ℝ] Matrix I J ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h : ContDiffAt ℝ 2 (fun y i j => F y i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hf i)
  exact L.contDiff.contDiffAt.comp x h

omit [DecidableEq I] in
theorem entry_smooth {F : T → Matrix I J ℝ}
    (hf : ContDiffAt ℝ 2 F x) (i : I) (j : J) :
    ContDiffAt ℝ 2 (fun y => F y i j) x :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp x hf

omit [DecidableEq I] in
theorem gram_smooth {F : T → Matrix I J ℝ}
    (hf : ∀ i j, ContDiffAt ℝ 2 (fun y => F y i j) x) :
    ContDiffAt ℝ 2 (fun y => F y * (F y)ᵀ) x := by
  apply matrix_smooth
  intro i j
  simp only [Matrix.mul_apply, transpose_apply]
  exact ContDiffAt.sum fun k _ => (hf i k).mul (hf j k)

theorem smooth {F : T → Matrix I J ℝ} {C : T → Matrix I K ℝ}
    (hf : ∀ i j, ContDiffAt ℝ 2 (fun y => F y i j) x)
    (hc : ∀ i k, ContDiffAt ℝ 2 (fun y => C y i k) x)
    (hu : IsUnit (1 - l • (F x * (F x)ᵀ))) :
    ContDiffAt ℝ 2 (fun y => rarePotential l (F y) (C y)) x := by
  have hA : ContDiffAt ℝ 2 (fun y => 1 - l • (F y * (F y)ᵀ)) x :=
    contDiffAt_const.sub (contDiffAt_const.fun_smul (gram_smooth hf))
  have hR : ContDiffAt ℝ 2 (fun y => R l (F y * (F y)ᵀ)) x := by
    have hh := (contDiffAt_ringInverse ℝ (n := 2) hu.unit).comp x hA
    simpa only [Function.comp_def, R, Matrix.nonsing_inv_eq_ringInverse] using hh
  have hP : ContDiffAt ℝ 2 (fun y => P l (F y * (F y)ᵀ)) x := (gram_smooth hf).mul hR
  have h : ContDiffAt ℝ 2 (fun y => hsDot (C y * (C y)ᵀ) (P l (F y * (F y)ᵀ))) x := by
    simp only [hsDot_sum]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (entry_smooth (gram_smooth hc) i j).mul (entry_smooth hP i j)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hA.continuousAt (Units.isOpen.mem_nhds hu)] with y hy
  rw [rarePotential, P_gram (S := F y) hy]

end Smooth

section Curve

variable {X : ℝ → Matrix I I ℝ} {U : Matrix I I ℝ} {x : ℝ}

theorem R_deriv (hX : HasDerivAt X U x) (hu : IsUnit (1 - l • X x)) :
    HasDerivAt (fun s => R l (X s)) (l • (R l (X x) * U * R l (X x))) x := by
  have h := inverse ((hX.const_smul l).const_sub 1) hu
  simpa only [Pi.smul_apply, R, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul] using h

theorem P_deriv (hX : HasDerivAt X U x) (hu : IsUnit (1 - l • X x)) :
    HasDerivAt (fun s => P l (X s)) (R l (X x) * U * R l (X x)) x := by
  have h := product hX (R_deriv hX hu)
  refine h.congr_deriv ?_
  conv_rhs => lhs; lhs; rw [← R_eq hu]
  simp only [P, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_assoc]

theorem sandwich_deriv (hX : HasDerivAt X U x) (hu : IsUnit (1 - l • X x)) :
    let A := R l (X x)
    HasDerivAt (fun s => R l (X s) * U * R l (X s))
      ((2*l) • (A * U * A * U * A)) x := by
  intro A
  have h := R_deriv hX hu
  refine (product (right U h) h).congr_deriv ?_
  simp only [A, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, two_mul, add_smul]

end Curve

end Entangled.Spectral.PlaneRare
