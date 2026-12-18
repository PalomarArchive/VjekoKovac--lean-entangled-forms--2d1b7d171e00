module

public import Entangled.ShiftHeat

/-!
# Growth and decay estimates for bounded cells in §6.2

The square roots of the cell masses enter the normalized matrix entries.
We track their derivatives without a lower bound uniform in the grid.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Real Filter
open scoped Topology

variable {μ : Measure ℝ}

section Bounds

/-- Bounded-cell assumption used for the polynomial estimates below.
The zero label can be discarded since all adjoining padded inputs vanish. -/
theorem cellMeasure_bounded (n m : ℕ) {a : Fin (m+2)} (ha : a ≠ 0) :
    ∀ᵐ x : ℝ ∂cellMeasure n m a, |x| ≤ n := by
  filter_upwards [ae_restrict_mem (symbol_measurable n m (measurableSet_singleton a))]
    with x hx
  have he : symbol n m x = a := hx
  have hy : x ∈ Ico (-(n:ℝ)) n := by
    by_contra h
    rw [symbol, ite_eq_right h] at he
    exact ha he.symm
  exact abs_le.mpr ⟨hy.1,hy.2.le⟩

theorem gaussianCellFirst_bound (hμ : μ ≤ volume) {r s : ℝ} (hs : 0 < s) (p : ℝ)
    (hx : ∀ᵐ x ∂μ, |x| ≤ r) :
    |gaussianCellFirst μ s p| ≤ (r + |p|)/s * gaussianCell μ s p := by
  rw [gaussianCellFirst, gaussianCell, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ).const_mul _) ?_
  filter_upwards [hx] with x h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Heat.g_pos hs _), abs_div, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left h _)) hs.le)
    (Heat.g_pos hs _).le

theorem gaussianCellSecond_bound (hμ : μ ≤ volume) {r s : ℝ} (hs : 0 < s) (p : ℝ)
    (hx : ∀ᵐ x ∂μ, |x| ≤ r) :
    |gaussianCellSecond μ s p| ≤ ((r + |p|)^2 + s)/s^2 * gaussianCell μ s p := by
  rw [gaussianCellSecond, gaussianCell, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ).const_mul _) ?_
  filter_upwards [hx] with x h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Heat.g_pos hs _), abs_div,
    abs_of_nonneg (sq_nonneg s)]
  apply mul_le_mul_of_nonneg_right _ (Heat.g_pos hs _).le
  apply div_le_div_of_nonneg_right _ (sq_nonneg s)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos hs, ← sq_abs]
  exact add_le_add_left (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add_left h _)) _) _

theorem gaussianCell_decay (hμ : μ ≤ volume) {r s : ℝ} (hs : 0 < s) (p : ℝ)
    (hx : ∀ᵐ x ∂μ, |x| ≤ r) :
    gaussianCell μ s p ≤
      μ.real univ * exp (r^2/(2*s)) / √(2*π*s) * exp (-p^2/(4*s)) := by
  have : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt ?_ (measure_Icc_lt_top (μ := volume) (a := -r) (b := r))⟩
    refine le_trans (b := μ (Icc (-r) r)) ?_ (hμ _)
    exact measure_mono_ae (hx.mono fun x h _ => abs_le.mp h)
  let C := exp (r^2/(2*s)) / √(2*π*s) * exp (-p^2/(4*s))
  have hb : ∀ᵐ x ∂μ, Heat.g s (x-p) ≤ C := by
    filter_upwards [hx] with x h
    have hh := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at hh
    unfold Heat.g C
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    field_simp
    nlinarith [sq_nonneg (p - 2*x)]
  refine (integral_mono_ae (((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ)
    (integrable_const C) hb).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  unfold C
  ring


end Bounds

section Roots

def rootFirst (μ : Measure ℝ) (s p : ℝ) : ℝ :=
  gaussianCellFirst μ s p / (2 * √(gaussianCell μ s p))

def rootSecond (μ : Measure ℝ) (s p : ℝ) : ℝ :=
  (gaussianCellSecond μ s p - 2 * rootFirst μ s p ^ 2) / (2 * √(gaussianCell μ s p))

theorem root_first (hμ : μ ≤ volume) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    HasDerivAt (fun u => √(gaussianCell μ s u)) (rootFirst μ s p) p := by
  by_cases h : μ = 0
  · subst μ
    simpa [rootFirst, gaussianCell, gaussianCellFirst] using hasDerivAt_const p (0:ℝ)
  · exact (gaussianCell_first hμ hs p).2.sqrt (gaussianCell_positive hμ h hs p).ne'

theorem root_second (hμ : μ ≤ volume) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    HasDerivAt (rootFirst μ s) (rootSecond μ s p) p := by
  by_cases h : μ = 0
  · subst μ
    unfold rootFirst
    simpa [rootFirst, rootSecond, gaussianCell, gaussianCellFirst, gaussianCellSecond]
      using hasDerivAt_const p (0:ℝ)
  have hp := Real.sqrt_pos.mpr (gaussianCell_positive hμ h hs p)
  convert (gaussianCell_second hμ hs p).2.div
    ((root_first hμ hs p).const_mul 2) (by positivity) using 1
  · rfl
  unfold rootSecond rootFirst
  field_simp

theorem root_scale (hμ : μ ≤ volume) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (p : ℝ) :
    HasDerivAt (fun u => √(gaussianCell μ (α*u^2) p))
      (α*t * gaussianCellSecond μ (α*t^2) p / (2 * √(gaussianCell μ (α*t^2) p))) t := by
  by_cases h : μ = 0
  · subst μ
    simpa [gaussianCell, gaussianCellSecond] using hasDerivAt_const t (0:ℝ)
  · exact (gaussianCell_scale hμ hα ht p).sqrt
      (gaussianCell_positive hμ h (by positivity) p).ne'

private theorem root_bound {m v C : ℝ} (hm : 0 ≤ m) (hv : |v| ≤ C*m) :
    |v/(2*√m)| ≤ C/2 * √m := by
  rcases hm.eq_or_lt with h|h
  · simp [← h]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √m), div_le_iff₀ (by positivity)]
  exact hv.trans_eq (by rw [show C/2 * √m * (2 * √m) = C * (√m)^2 by ring,
    Real.sq_sqrt hm])

theorem rootFirst_bound (hμ : μ ≤ volume) {r s : ℝ} (hs : 0 < s) (p : ℝ)
    (hx : ∀ᵐ x ∂μ, |x| ≤ r) :
    |rootFirst μ s p| ≤ (r + |p|)/s / 2 * √(gaussianCell μ s p) :=
  root_bound (integral_nonneg (fun _ => (Heat.g_pos hs _).le))
    (gaussianCellFirst_bound hμ hs p hx)

theorem rootSecond_bound (hμ : μ ≤ volume) {r s : ℝ} (hs : 0 < s) (p : ℝ)
    (hx : ∀ᵐ x ∂μ, |x| ≤ r) :
    |rootSecond μ s p| ≤
      (((r + |p|)^2 + s)/s^2 + 2 * ((r + |p|)/s/2)^2) / 2 * √(gaussianCell μ s p) := by
  have hm : 0 ≤ gaussianCell μ s p := integral_nonneg fun _ => (Heat.g_pos hs _).le
  have hv := pow_le_pow_left₀ (abs_nonneg _) (rootFirst_bound hμ hs p hx) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hm] at hv
  refine root_bound hm ((abs_sub _ _).trans ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * rootFirst μ s p ^ 2), add_mul,
    mul_assoc 2]
  exact add_le_add (gaussianCellSecond_bound hμ hs p hx)
    (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem root_scale_bound (hμ : μ ≤ volume) {r α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (p : ℝ) (hx : ∀ᵐ x ∂μ, |x| ≤ r) :
    |deriv (fun u => √(gaussianCell μ (α*u^2) p)) t| ≤
      (α*t * (((r + |p|)^2 + α*t^2)/(α*t^2)^2)) / 2 * √(gaussianCell μ (α*t^2) p) := by
  have hs : 0 < α*t^2 := by positivity
  have hm : 0 ≤ gaussianCell μ (α*t^2) p := integral_nonneg fun _ => (Heat.g_pos hs _).le
  rw [(root_scale hμ hα ht p).deriv]
  refine root_bound hm ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < α*t), mul_assoc (α*t)]
  exact mul_le_mul_of_nonneg_left (gaussianCellSecond_bound hμ hs p hx) (by positivity)

end Roots

end Entangled.ContinuousGrid
