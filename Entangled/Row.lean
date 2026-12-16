module

public import Entangled.Variance
public import Entangled.Targets

@[expose] public section

/-!
# A single selected leaf of an edge

In the two-edge path, the first coordinate is the common vertex and the
second is the selected leaf. These are the scalar functionals from §§2 and 5,
before any change of measure. Only the original probability measures are
needed when both exponents equal two.
-/

noncomputable section
namespace Entangled
open MeasureTheory Set
open scoped ENNReal

variable {V : Type} {q : ℕ}

/-- Integrate over the leaf, keeping the column coordinate fixed. -/
def rowMean (j : V) (F : Plane → ℂ) (t : Path V q) (x : ℝ) : ℂ :=
  ∫ y, F (x,y) ∂cell (base t j) (width t)

/-- The squared conditional mean with the leaf multiplier. -/
def rowEnergy (i j : V) (F : Plane → ℂ) (σ : Path V q → V → Fin q → ℂ)
    (t : Path V q) : ℝ :=
  ∫ x, ‖∫ y, F (x,y) * digitFn (base t j) (width t) (σ t j) y
    ∂cell (base t j) (width t)‖^2 ∂cell (base t i) (width t)

/-- The analogous quantity without the multiplier, used for telescoping. -/
def rowPotential (i j : V) (F : Plane → ℂ) (t : Path V q) : ℝ :=
  ∫ x, ‖rowMean j F t x‖^2 ∂cell (base t i) (width t)

/-- The two projected intervals can be at different depths. -/
theorem rectangle_memLp (hq : 2 ≤ q) (i j : V) (F : Plane → ℂ) (hF : MemLp F 2 square)
    (s t : Path V q) :
    MemLp F 2 ((cell (base s i) (width s)).prod (cell (base t j) (width t))) := by
  rw [square, cell_unit, Measure.prod_restrict] at hF
  rw [cell, cell, Measure.prod_smul_right, Measure.prod_smul_left, Measure.prod_restrict]
  have hle := Measure.restrict_mono_set (volume.prod volume)
    (prod_mono (interval_inside_unit hq s i) (interval_inside_unit hq t j))
  exact ((hF.mono_measure hle).smul_measure ENNReal.ofReal_ne_top).smul_measure
    ENNReal.ofReal_ne_top

theorem row_slices {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Plane → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x,y)) 2 ν := by
  have h2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  filter_upwards [(hF.integrable (by norm_num)).prod_right_ae, h2.prod_right_ae] with x hx hx'
  exact (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mpr hx'

theorem integral_row_memLp {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Plane → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, F (x,y) ∂ν) 2 μ := by
  have h2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hm := hF.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq_norm hm).mpr
    (h2.integral_prod_left.mono' (hm.norm.pow 2) ?_)
  filter_upwards [row_slices hF] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact mean_sq_le hx

theorem row_memLp (hq : 2 ≤ q) (i j : V) (F : Plane → ℂ) (hF : MemLp F 2 square)
    (σ : Path V q → V → Fin q → ℂ) (P : Set V) (hs : Signs P σ) (t : Path V q) :
    MemLp (fun x => ∫ y, F (x,y) * digitFn (base t j) (width t) (σ t j) y
      ∂cell (base t j) (width t)) 2 (cell (base t i) (width t)) := by
  have hμ := cell_probability (base t i) (width_pos t hq)
  have hν := cell_probability (base t j) (width_pos t hq)
  have h := rectangle_memLp hq i j F hF t t
  refine integral_row_memLp (F := fun z => F z *
    digitFn (base t j) (width t) (σ t j) z.2)
    (h.of_le (h.aestronglyMeasurable.mul
      ((measurable_digitFn _ _ _).comp measurable_snd).aestronglyMeasurable) ?_)
  refine Filter.Eventually.of_forall fun z => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t j) _)

theorem rowMean_sq_integrable (hq : 2 ≤ q) (i j : V) (F : Plane → ℂ) (hF : MemLp F 2 square)
    (s t : Path V q) :
    Integrable (fun x => ‖rowMean j F t x‖^2) (cell (base s i) (width s)) := by
  have hμ := cell_probability (base s i) (width_pos s hq)
  have hν := cell_probability (base t j) (width_pos t hq)
  have h := integral_row_memLp (rectangle_memLp hq i j F hF s t)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem rowPotential_le (hq : 2 ≤ q) (i j : V) (F : Plane → ℂ) (hF : MemLp F 2 square)
    (t : Path V q) : rowPotential i j F t ≤
      ∫ z, ‖F z‖^2 ∂(cell (base t i) (width t)).prod (cell (base t j) (width t)) := by
  have hμ := cell_probability (base t i) (width_pos t hq)
  have hν := cell_probability (base t j) (width_pos t hq)
  have h := rectangle_memLp hq i j F hF t t
  have h2 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  rw [integral_prod _ h2]
  refine integral_mono_ae (rowMean_sq_integrable hq i j F hF t t) h2.integral_prod_left ?_
  filter_upwards [row_slices h] with x hx
  exact mean_sq_le hx

end Entangled
