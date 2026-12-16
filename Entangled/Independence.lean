module

public import Entangled.Boxes
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-!
# Disjoint edge factors inside a box

The factorization uses the independent interval measures inside a box.
It requires no independence between the digits of the two edges under the
transition law, which is an entirely different measure.
-/

namespace Entangled
open MeasureTheory ProbabilityTheory

variable {V E : Type} [Fintype V] [Fintype E] {q : ℕ}

theorem disjoint_edge_indep (G : Graph V E) (hq : 2 ≤ q) (t : Path V q) (e f : E)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f}) :
    IndepFun (edge G e) (edge G f) (boxMeasure t) := by
  let μ : V → Measure ℝ := fun i => cell (base t i) (width t)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => cell_probability _ (width_pos t hq)
  have hi : iIndepFun (fun (i : V) (x : V → ℝ) => x i) (boxMeasure t) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have cross (i j : V) (h₁ : i ∈ ({G.left e, G.right e} : Set V))
      (h₂ : j ∈ ({G.left f, G.right f} : Set V)) : i ≠ j := by
    rintro rfl
    exact Set.disjoint_left.mp hd h₁ h₂
  refine hi.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    (G.left e) (G.right e) (G.left f) (G.right f) ?_ ?_ ?_ ?_
  all_goals exact cross _ _ (by simp) (by simp)

theorem disjoint_edge_integral (G : Graph V E) (hq : 2 ≤ q) (t : Path V q) (e f : E)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (F H : Plane → ℂ) (hF : AEMeasurable F ((boxMeasure t).map (edge G e)))
    (hH : AEMeasurable H ((boxMeasure t).map (edge G f))) :
    (∫ x, F (edge G e x) * H (edge G f x) ∂boxMeasure t) =
      (∫ x, F (edge G e x) ∂boxMeasure t) * (∫ x, H (edge G f x) ∂boxMeasure t) := by
  have he := (measurable_edge G e).aemeasurable (μ := boxMeasure t)
  have hf := (measurable_edge G f).aemeasurable (μ := boxMeasure t)
  exact ((disjoint_edge_indep G hq t e f hd).comp₀ he hf hF hH).integral_fun_mul_eq_mul_integral
    (hF.comp_aemeasurable he).aestronglyMeasurable (hH.comp_aemeasurable hf).aestronglyMeasurable

end Entangled
