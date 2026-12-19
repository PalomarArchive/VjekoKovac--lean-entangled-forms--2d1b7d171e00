module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Uniform interval measures and digit multipliers

The subdivision intervals are half open, including at the rightmost child.
These results concern the independent average *inside* a box. No law of
the digit vector used to select the next box occurs here.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Entangled

/-- Uniform probability measure on the cell with left endpoint `a` and length `h > 0`. -/
def cell (a h : ℝ) : Measure ℝ :=
  ENNReal.ofReal h⁻¹ • (volume.restrict (Set.Ico a (a + h)))

theorem cell_probability (a : ℝ) {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (cell a h) := by
  constructor
  rw [cell, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
    add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hh.ne',
    ENNReal.ofReal_one]

/-- At the root this is exactly Lebesgue measure restricted to the unit interval. -/
@[simp] theorem cell_unit : cell 0 1 = volume.restrict (Ico 0 1) := by
  simp [cell]

private theorem consecutive_intervals (μ : Measure ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, μ (Ico (a + (i : ℝ) * r) (a + (i : ℝ) * r + r))) =
      μ (Ico a (a + (n : ℝ) * r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right hr.le)]
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- Uniform refinement preserves integration over every measurable test set. -/
theorem cell_split (a : ℝ) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∑ d : Fin q, cell (a + (d.val : ℝ) * (h / q)) (h / q) s) =
      (q : ℝ≥0∞) * cell a h s := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have heq : (q : ℝ) * (h / q) = h := by field_simp
  have hscale : ENNReal.ofReal (h / (q : ℝ))⁻¹ = (q : ℝ≥0∞) * ENNReal.ofReal h⁻¹ := by
    rw [inv_div, div_eq_mul_inv, ENNReal.ofReal_mul hq'.le, ENNReal.ofReal_natCast]
  have hsum := consecutive_intervals (volume.restrict s) a (show 0 < h / q by positivity) q
  rw [heq, ← Fin.sum_univ_eq_sum_range] at hsum
  simp only [Measure.restrict_apply measurableSet_Ico, inter_comm _ s] at hsum
  simp only [cell, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  rw [← Finset.mul_sum, hsum, hscale, mul_assoc]

/-- The extension by zero of a function taking the value `c d` on child `d`. -/
def digitFn {q : ℕ} (a h : ℝ) (c : Fin q → ℂ) (x : ℝ) : ℂ :=
  ∑ d : Fin q, (Set.Ico (a + (d.val : ℝ) * (h / q))
    (a + (d.val : ℝ) * (h / q) + h / q)).indicator (fun _ => c d) x

theorem measurable_digitFn {q : ℕ} (a h : ℝ) (c : Fin q → ℂ) :
    Measurable (digitFn a h c) :=
  Finset.measurable_fun_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)

private theorem child_right_le (a : ℝ) {r : ℝ} (hr : 0 < r) {i j : ℕ} (hij : i < j) :
    a + i * r + r ≤ a + j * r := by
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from hij)
  linarith [mul_le_mul_of_nonneg_right h hr.le]

/-- On each child the multiplier is exactly the prescribed digit coefficient. -/
theorem digitFn_on_child (a : ℝ) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q)
    (c : Fin q → ℂ) (d : Fin q) {x : ℝ}
    (hx : x ∈ Ico (a + (d.val : ℝ) * (h / q)) (a + (d.val : ℝ) * (h / q) + h / q)) :
    digitFn a h c x = c d := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr : 0 < h / q := by positivity
  unfold digitFn
  rw [Finset.sum_eq_single d, indicator_of_mem hx]
  · intro j _ hj
    apply indicator_of_notMem
    intro hy
    rcases lt_or_gt_of_ne hj with hjd | hdj
    · exact (not_lt_of_ge ((child_right_le a hr hjd).trans hx.1)) hy.2
    · exact (not_lt_of_ge ((child_right_le a hr hdj).trans hy.1)) hx.2
  · simp

theorem digitFn_norm_le_one (a : ℝ) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q)
    (c : Fin q → ℂ) (hc : ∀ d, ‖c d‖ ≤ 1) (x : ℝ) : ‖digitFn a h c x‖ ≤ 1 := by
  by_cases H : ∃ d : Fin q, x ∈ Ico (a + (d.val : ℝ) * (h / q))
      (a + (d.val : ℝ) * (h / q) + h / q)
  · obtain ⟨d, hd⟩ := H
    rw [digitFn_on_child a hh hq c d hd]
    exact hc d
  · have hzero : digitFn a h c x = 0 := Finset.sum_eq_zero fun d _ =>
      indicator_of_notMem (fun hd => H ⟨d, hd⟩) _
    rw [hzero, norm_zero]
    exact zero_le_one

/-- Every child has probability `1/q` for the local average. -/
theorem cell_child (a : ℝ) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) (d : Fin q) :
    cell a h (Ico (a + (d.val : ℝ) * (h / q)) (a + (d.val : ℝ) * (h / q) + h / q)) =
      ENNReal.ofReal (q : ℝ)⁻¹ := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr : 0 < h / q := by positivity
  have hb := child_right_le a hr d.isLt
  rw [show (q : ℝ) * (h / q) = h by field_simp] at hb
  rw [cell, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) hb),
    Real.volume_Ico, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity),
    show h⁻¹ * (h / q) = (q : ℝ)⁻¹ by field_simp]

theorem digitFn_mean_zero (a : ℝ) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q)
    (c : Fin q → ℂ) (hc : ∑ d, c d = 0) : ∫ x, digitFn a h c x ∂cell a h = 0 := by
  have := cell_probability a hh
  unfold digitFn
  rw [integral_finsetSum]
  · simp only [integral_indicator measurableSet_Ico, setIntegral_const, measureReal_def,
      cell_child a hh hq, ← Finset.smul_sum, hc, smul_zero]
  · intro d _
    exact (integrable_const (c d)).indicator measurableSet_Ico

end Entangled
