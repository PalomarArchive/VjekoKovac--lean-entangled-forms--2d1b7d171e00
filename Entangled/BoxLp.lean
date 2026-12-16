module

public import Entangled.Marginal

@[expose] public section

/-!
# Local integrability of the graph product

The restriction and rescaling of each endpoint interval preserve membership
in each input space. This handles every box in the tree, including those
with zero path probability.
-/

noncomputable section
namespace Entangled

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype E] {q : ℕ}

/-- The multi-factor exponent in mathlib's Hölder theorem equals one. -/
theorem Holder.total_ennreal {p : E → ℝ} (hp : Holder p) :
    (∑ e, (ENNReal.ofReal (p e))⁻¹)⁻¹ = 1 := by
  have hpos : ∀ e, 0 < p e := fun e => zero_lt_one.trans (hp.interior e)
  have he (e : E) : (ENNReal.ofReal (p e))⁻¹ = ENNReal.ofReal (1 / p e) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (hpos e)]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intro e _; exact one_div_nonneg.mpr (hpos e).le),
    hp.total, ENNReal.ofReal_one, inv_one]

/-- Joint integrability given the marginal hypotheses for each edge. -/
theorem graphProduct_integrable (G : Graph V E) (p : E → ℝ) (hp : Holder p)
    (F : E → Plane → ℂ) (μ : Measure (V → ℝ))
    (hF : ∀ e, MemLp (F e) (ENNReal.ofReal (p e)) (μ.map (edge G e))) :
    Integrable (graphProduct G F) μ := by
  have h := MemLp.fun_prod (f := fun e => F e ∘ edge G e) (s := Finset.univ)
    (p := fun e => ENNReal.ofReal (p e)) (μ := μ)
    (fun e _ => (hF e).comp_of_map (measurable_edge G e).aemeasurable)
  rw [hp.total_ennreal, memLp_one_iff_integrable] at h
  exact h

variable [Fintype V] [DecidableEq V]

/-- On each box the pushforward on the two endpoints is a finite rescaling of
the original area measure restricted to the projected rectangle. -/
theorem box_edge_memLp (G : Graph V E) (hq : 2 ≤ q) (e : E) {f : Plane → ℂ}
    {r : ℝ≥0∞} (hf : MemLp f r square) (t : Path V q) :
    MemLp f r ((boxMeasure t).map (edge G e)) := by
  rw [square, cell_unit, Measure.prod_restrict] at hf
  rw [box_edge G hq t e, cell, cell, Measure.prod_smul_right,
    Measure.prod_smul_left, Measure.prod_restrict]
  have hle := Measure.restrict_mono_set (volume.prod volume)
    (prod_mono (interval_inside_unit hq t (G.left e)) (interval_inside_unit hq t (G.right e)))
  exact ((hf.mono_measure hle).smul_measure ENNReal.ofReal_ne_top).smul_measure
    ENNReal.ofReal_ne_top

/-- The unmodulated graph product is integrable inside every box. -/
theorem box_integrable (G : Graph V E) (hq : 2 ≤ q) (p : E → ℝ) (hp : Holder p)
    (F : E → Plane → ℂ) (hF : Inputs p F square) (t : Path V q) :
    Integrable (graphProduct G F) (boxMeasure t) :=
  graphProduct_integrable G p hp F (boxMeasure t) (fun e => box_edge_memLp G hq e (hF e) t)

end Entangled
