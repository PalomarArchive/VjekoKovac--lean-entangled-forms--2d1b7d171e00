module

public import Entangled.ShiftForward

/-!
# Division on a coordinate hyperplane, §6.3

We work on the Fourier side. The quotient at a zero of a coordinate
is defined by the segment integral of a derivative. The fundamental
theorem of calculus gives the factorization also on the hyperplane.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer
open MeasureTheory Set SchwartzMap
open scoped LineDeriv Topology ContDiff

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Multiply only the i-th coordinate by t. -/
def shrink (i : V) (t : ℝ) : (V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.id ℝ _ + (t - 1) •
    (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ).smulRight (Green.dir i)

omit [Fintype V] in
theorem shrink_apply (i : V) (t : ℝ) (x : V → ℝ) :
    shrink i t x = x + (t-1) • (x i • Green.dir i) := rfl

omit [Fintype V] in
theorem shrink_diag (i : V) (t : ℝ) (x : V → ℝ) :
    shrink i t x i = t * x i := by
  simp [shrink_apply, Green.dir]
  ring

omit [Fintype V] in
theorem shrink_off {i j : V} (h : j ≠ i) (t : ℝ) (x : V → ℝ) :
    shrink i t x j = x j := by
  simp [shrink_apply, Green.dir, Pi.single_eq_of_ne h]

theorem shrink_continuous (i : V) : Continuous (shrink i) := by
  unfold shrink
  fun_prop

theorem shrink_norm (i : V) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ‖shrink i t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  by_cases hj : j = i
  · subst j
    rw [shrink_diag, norm_mul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_le_pi_norm x i)
  · rw [shrink_off hj]
    exact norm_le_pi_norm x j

/-- At small i-th coordinate only the unit ball can lose radial weight. -/
theorem shrink_weight {i : V} {x : V → ℝ} (hi : |x i| ≤ 1) (t : ℝ) :
    ‖x‖ ≤ max 1 ‖shrink i t x‖ := by
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).mpr
  intro j
  by_cases hj : j = i
  · exact le_max_of_le_left (by simpa [hj] using hi)
  · rw [← shrink_off hj t x]
    exact le_max_of_le_right (norm_le_pi_norm (shrink i t x) j)

/-- The value at x i = 0 is the derivative in direction i. -/
def divideAt (i : V) (f : 𝓢(V → ℝ, ℂ)) (x : V → ℝ) : ℂ :=
  ∫ t in Ioc (0:ℝ) 1, (∂_{Green.dir i} f) (shrink i t x)

theorem divideAt_spec (i : V) (f : 𝓢(V → ℝ, ℂ))
    (hf : ∀ x : V → ℝ, x i = 0 → f x = 0) (x : V → ℝ) :
    x i • divideAt i f x = f x := by
  let g (t : ℝ) := x i • (∂_{Green.dir i} f) (shrink i t x)
  have hc : Continuous g := by
    have he := shrink_continuous i
    have hj := (∂_{Green.dir i} f).continuous
    unfold g
    fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s => f (shrink i s x)) (g t) t := by
    have hh : HasDerivAt (fun s => shrink i s x) (x i • Green.dir i) t := by
      simpa only [one_smul, shrink_apply] using
        ((((hasDerivAt_id' t).sub_const 1).smul_const (x i • Green.dir i)).const_add x)
    unfold g
    rw [lineDerivOp_apply_eq_fderiv, ← map_smul]
    exact (f.differentiableAt.hasFDerivAt.comp_hasDerivAt t hh)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, hf (shrink i 0 x) (by rw [shrink_diag, zero_mul]),
    sub_zero, show shrink i 1 x = x by simp [shrink_apply]] at hh
  unfold divideAt
  rw [← integral_smul]
  exact hh

end Entangled.Transfer
