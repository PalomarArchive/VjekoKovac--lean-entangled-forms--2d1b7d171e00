module

public import Entangled.EnlargedDensity
public import Entangled.ShiftHeat
public import Entangled.ShiftCone

/-!
# Gaussian variation bounds in the enlarged cell measure

The row direction Z is unbounded on the line. Its normalized cell average
can nevertheless be squared in estimates with the enlarged measure, even
on the unbounded outside cell.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory

variable {μ : Measure ℝ} {α t : ℝ}

/-- The enlarged reference mass for a restriction of Lebesgue measure. -/
def enlargedCell (μ : Measure ℝ) (t p : ℝ) : ℝ :=
  ∫ x, Heat.enlarged t (x-p) ∂μ

/-- Average on the cell of the normalized direction t ∂ₚ log g. -/
def cellDirection (μ : Measure ℝ) (α t p : ℝ) : ℝ :=
  t * gaussianCellFirst μ (α*t^2) p / gaussianCell μ (α*t^2) p

theorem cellDirection_mul (hμ : μ ≤ volume) (ha : 0 < α) (ht : 0 < t) (p : ℝ) :
    cellDirection μ α t p * gaussianCell μ (α*t^2) p = t * gaussianCellFirst μ (α*t^2) p := by
  by_cases hm : μ = 0
  · simp [hm, gaussianCell, gaussianCellFirst]
  exact div_mul_cancel₀ _ (gaussianCell_positive hμ hm (by positivity) p).ne'

theorem gaussianCell_le_enlarged (hμ : μ ≤ volume) (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (p : ℝ) :
    gaussianCell μ (α*t^2) p ≤ 4^8 * enlargedCell μ t p := by
  have ha0 : 0 < α := by linarith
  rw [enlargedCell, ← integral_const_mul]
  exact integral_mono (((Heat.g_integrable (by positivity)).comp_sub_right p).mono_measure hμ)
    ((((Heat.enlarged_integrable ht).comp_sub_right p).mono_measure hμ).const_mul _)
    (fun x => Heat.gaussian_le_enlarged ha ha' ht (x-p))

/-- Integrate the affine lower support of the square at the cell average.
This gives the bound without any lower bound on the cell mass. -/
theorem gaussianCell_direction_sq (hμ : μ ≤ volume) (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (p : ℝ) :
    (1 + cellDirection μ α t p ^ 2) * gaussianCell μ (α*t^2) p ≤
      4^8 * enlargedCell μ t p := by
  have ha0 : 0 < α := by linarith
  have hs : 0 < α*t^2 := by positivity
  let z := cellDirection μ α t p
  have hi := ((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ
  have hi' := (gaussianCell_first hμ hs p).1
  calc
    _ = (1-z^2) * gaussianCell μ (α*t^2) p +
          (2*z*t) * gaussianCellFirst μ (α*t^2) p := by
      rw [mul_assoc (2*z), ← cellDirection_mul hμ ha0 ht p]
      unfold z
      ring
    _ ≤ _ := by
      rw [gaussianCell, gaussianCellFirst, enlargedCell, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi.const_mul _) (hi'.const_mul _)]
      refine integral_mono ((hi.const_mul _).add (hi'.const_mul _))
        ((((Heat.enlarged_integrable ht).comp_sub_right p).mono_measure hμ).const_mul _) ?_
      intro x
      refine le_trans ?_ (Heat.gaussian_moment_le_enlarged ha ha' ht (x-p))
      dsimp only
      rw [← mul_assoc (2*z*t), ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Heat.g_pos hs _).le
      rw [show 2*z*t*((x-p)/(α*t^2)) = 2*z*((x-p)/(α*t)) by field_simp]
      nlinarith [sq_nonneg (z - (x-p)/(α*t))]

/-- The second centre derivative is controlled uniformly after scaling. -/
theorem gaussianCell_second_le_enlarged (hμ : μ ≤ volume) (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (p : ℝ) :
    |t^2 * gaussianCellSecond μ (α*t^2) p| ≤ 4^8 * enlargedCell μ t p := by
  have ha0 : 0 < α := by linarith
  have hs : 0 < α*t^2 := by positivity
  rw [gaussianCellSecond, enlargedCell, ← integral_const_mul, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((((Heat.enlarged_integrable ht).comp_sub_right p).mono_measure hμ).const_mul _) ?_
  filter_upwards with x
  refine le_trans ?_ (Heat.gaussian_moment_le_enlarged ha ha' ht (x-p))
  rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_pos (Heat.g_pos hs _)]
  apply mul_le_mul_of_nonneg_right _ (Heat.g_pos hs _).le
  rw [show t^2 * (((x-p)^2-α*t^2)/(α*t^2)^2) =
    ((x-p)/(α*t))^2 - α⁻¹ by field_simp]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.mpr ha0), add_comm]
  exact add_le_add_left (inv_le_one_of_one_le₀ ha) _


theorem enlargedMass_cell (n m : ℕ) (t p : ℝ) (i : Fin (m+2)) :
    enlargedMass n m t p i = enlargedCell (cellMeasure n m i) t p := by
  rw [enlargedMass, fibre, integral_indicator (symbol_measurable n m (measurableSet_singleton i))]
  rfl

theorem gaussianCell_direction_sq_grid (n m : ℕ) (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (p : ℝ) (i : Fin (m+2)) :
    (1 + cellDirection (cellMeasure n m i) α t p ^ 2) *
      gaussianCell (cellMeasure n m i) (α*t^2) p ≤ 4^8 * enlargedMass n m t p i := by
  rw [enlargedMass_cell]
  exact gaussianCell_direction_sq Measure.restrict_le_self ha ha' ht p

theorem gaussianCell_second_le_enlarged_grid (n m : ℕ) (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (p : ℝ) (i : Fin (m+2)) :
    |t^2 * gaussianCellSecond (cellMeasure n m i) (α*t^2) p| ≤
      4^8 * enlargedMass n m t p i := by
  rw [enlargedMass_cell]
  exact gaussianCell_second_le_enlarged Measure.restrict_le_self ha ha' ht p

end Entangled.ContinuousGrid
