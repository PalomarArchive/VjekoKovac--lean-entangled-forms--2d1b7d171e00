module

public import Entangled.MoveLogCalc

/-!
# Identification of both measure variations in §4.3

A direction need not be bounded independently of the cell count. For
each fixed matrix there is a neighbourhood of zero where all the
perturbed masses are nonnegative. On that neighbourhood the Gram
matrix is exactly affine in the measure parameter.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Filter
open scoped Topology

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {δ : ℝ}

omit [DecidableEq J] in
theorem polarization_self {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    polarization δ F V V = gramHessian δ F V := by
  have hh := gram_quadratic hd F V V (-1)
  have hz : gramHessian δ F 0 = 0 := by
    simp [gramHessian, hessian, integrand]
  rw [neg_one_smul, add_neg_cancel, hz] at hh
  linarith

omit [Fintype I] [DecidableEq I] in
theorem weightedColumns_zero (F : Matrix I J ℝ) (z : J → ℝ) :
    weightedColumns F ((0:ℝ) • z) = F := by
  simp [weightedColumns]

omit [Fintype I] [DecidableEq I] in
theorem gramMeasure_near (F : Matrix I J ℝ) (z : J → ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
      HasDerivAt (fun t : ℝ =>
        (weightedColumns F (t • z) * (weightedColumns F (t • z))ᵀ) i j) (corr F z i j) s := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 ≤ 1 + (t • z) j := by
    apply eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun t : ℝ => 1 + (t • z) j) 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (continuousAt_const.eventually_lt hc (show 0 < 1 + ((0:ℝ) • z) j by simp)).mono
      (fun _ ht => ht.le)
  filter_upwards [h.eventually_nhds] with s hs
  intro i j
  have hd : HasDerivAt (fun t : ℝ => t * corr F z i j + (F * Fᵀ) i j) (corr F z i j) s := by
    simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (corr F z i j)).add_const ((F * Fᵀ) i j)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hs] with t ht
  have he := eq_add_of_sub_eq (weighted_gram F ht)
  rw [he, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, corr]

/-- First variation of the trace functional at fixed weights. -/
theorem potential_measure_first (hd : 0 < δ) (F : Matrix I J ℝ) (z : J → ℝ) :
    HasDerivAt (fun t : ℝ => potential δ (weightedColumns F (t • z)))
      (logPair δ F (corr F z)) 0 := by
  simpa only [weightedColumns_zero] using
    (potential_hasDerivAt (F := fun t => weightedColumns F (t • z))
      hd (gramMeasure_near F z).self_of_nhds)

/-- The Hessian in the mixed-motion estimate is the actual second
derivative of the measure perturbation. -/
theorem potential_measure_second (hd : 0 < δ) (F : Matrix I J ℝ) (z : J → ℝ) :
    HasDerivAt (deriv (fun t : ℝ => potential δ (weightedColumns F (t • z))))
      (gramHessian δ F (corr F z)) 0 := by
  let G (t : ℝ) := weightedColumns F (t • z)
  have he : deriv (fun t : ℝ => potential δ (G t)) =ᶠ[𝓝 0]
      (fun t => logPair δ (G t) (corr F z)) :=
    (gramMeasure_near F z).mono fun _ ht => (potential_hasDerivAt (F := G) hd ht).deriv
  have h := logPair_hasDerivAt (F := G) (V := fun _ => corr F z) (W := 0)
    hd (gramMeasure_near F z).self_of_nhds (fun i j => hasDerivAt_const _ _)
  have hz : logPair δ F 0 = 0 := by simp [logPair]
  have hg : G 0 = F := weightedColumns_zero _ _
  rw [hg, hz, add_zero, polarization_self hd] at h
  exact h.congr_of_eventuallyEq he

namespace LogControl

variable {r u : I → ℝ} {s v z : J → ℝ} {B e : ℝ} {m : ℝ → ℝ} {dm x : ℝ}
    {F : ℝ → Matrix I J ℝ} {N : Matrix I J ℝ}

/-- The mixed-motion estimate with A and Q both written as derivatives.
The variable t is the weight parameter and y is the measure parameter. -/
theorem mixed_motion_deriv (h : LogControl (F x) N r s u v z B e)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 0 ≤ m x)
    (hm' : HasDerivAt m dm x) (hdm : |dm| ≤ m x * e)
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x)
    (hvel : ∀ i j, u i + v j ≤ B) :
    let E (t y : ℝ) := potential δ (weightedColumns (F t) (y • z))
    |deriv (fun t => m t * deriv (E t) 0) x| ≤
      (B^2 + 4*B) * (3+2*B^2) * Real.log (2/δ) * m x * e +
      m x * Real.sqrt (12 * B ^ 2 * (3+2*B^2) *
        (Real.log (2/δ) * e * deriv (deriv (E x)) 0)) := by
  intro E
  have ha (t : ℝ) : deriv (E t) 0 = logPair δ (F t) (corr (F t) z) :=
    (potential_measure_first hd _ _).deriv
  have hq : deriv (deriv (E x)) 0 = gramHessian δ (F x) (corr (F x) z) :=
    (potential_measure_second hd _ _).deriv
  simp_rw [hq,ha]
  exact h.mixed_motion hd hd' hm hm' hdm hf hvel

end LogControl
end Entangled.Spectral
