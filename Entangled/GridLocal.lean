module

public import Entangled.GridCells
public import Entangled.BoxMap
public import Entangled.Uniform

/-!
# Exact finite expansion of the local dyadic form on a grid

A cell can intersect several grid fibres. The coefficient for a grid
label is its full probability under the **child** cell, even when the
mesh of the grid and the q-adic mesh have no common refinement in the tree.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} {q : ℕ}

def mass (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) : ℝ :=
  (cell (base t i) (width t)).real (tag m ⁻¹' {b})

variable [Fintype V] [DecidableEq V] [Fintype E]

def form (G : Graph V E) (σ : Path V q → V → Fin q → ℂ) (m : ℕ)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : Path V q) : ℂ :=
  (Fintype.card (Digit V q) : ℝ)⁻¹ • ∑ d : Digit V q,
    (∑ a : V → Fin (m+1), (∏ i, mass m (d :: t) i (a i)) •
      (∏ e, U e (a (G.left e), a (G.right e)))) * ∏ i, σ t i (d i)

/-- Label every coordinate by its grid cell. -/
def labels (m : ℕ) (x : V → ℝ) (i : V) : Fin (m+1) := tag m (x i)

omit [Fintype V] [DecidableEq V] in
theorem labels_measurable (m : ℕ) : Measurable (@labels V m) := by
  apply Measurable.of_eval
  intro i
  exact (tag_measurable m).comp (measurable_pi_apply i)

omit [DecidableEq V] in
theorem labels_mass (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (a : V → Fin (m+1)) :
    ((boxMeasure t).map (labels m)).real {a} = ∏ i, mass m t i (a i) := by
  have hp : ∀ i, IsProbabilityMeasure (cell (base t i) (width t)) :=
    fun i => cell_probability _ (width_pos t hq)
  have he : labels m ⁻¹' {a} = univ.pi (fun i => tag m ⁻¹' {a i}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, labels, funext_iff]
  rw [measureReal_def, Measure.map_apply (labels_measurable m) (measurableSet_singleton a),
    he, boxMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem integral_labels (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (f : (V → Fin (m+1)) → ℂ) :
    (∫ x, f (labels m x) ∂boxMeasure t) =
      ∑ a : V → Fin (m+1), (∏ i, mass m t i (a i)) • f a := by
  have := box_probability hq t
  have hi : Integrable f ((boxMeasure t).map (labels m)) := Integrable.of_finite
  rw [← integral_map (labels_measurable m).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, integral_fintype hi]
  simp_rw [labels_mass hq]

/-- Every local graph integral with the grid inputs agrees exactly with
the finite sum. Neither a cancellation condition nor a bound on the grid
entries or digit coefficients is needed for this identity. -/
theorem local_eq (G : Graph V E) (hq : 2 ≤ q) (σ : Path V q → V → Fin q → ℂ)
    (m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) :
    localDyad G σ (fun i => U i ∘ project m) = form G σ m U := by
  funext t
  let f (a : V → Fin (m+1)) := ∏ e, U e (a (G.left e), a (G.right e))
  have hi (d : Digit V q) :
      Integrable (graphProduct G (fun i => U i ∘ project m)) (boxMeasure (d::t)) := by
    have := box_probability hq (d::t)
    have h : Integrable f ((boxMeasure (d::t)).map (labels m)) := Integrable.of_finite
    exact h.comp_measurable (labels_measurable m)
  rw [localDyad, integral_mask_split hq σ t G _ hi, form]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun d _ => ?_)
  exact congrArg (· * ∏ i, σ t i (d i)) (integral_labels hq m (d::t) f)

end Entangled.Grid
