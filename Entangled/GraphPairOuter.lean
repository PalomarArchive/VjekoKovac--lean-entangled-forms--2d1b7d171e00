module

public import Entangled.WindowEntries

/-!
# Outer sums for a single vertex of the local graph

Coordinates in the omitted set have probability counting measure.
The flag records whether the original distinguished kernel is also
needed as an absolute weight outside the star.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (r : V) (omitV : Set V) (w : Bool)

open Classical in
def outerRow (u : Parameter V) : ℝ :=
  ∑ x : V → Fin (m+2),
    (∏ i, if i ∈ omitV then (Fintype.card (Fin (m+2)) : ℝ)⁻¹ else (D.graph u).μ i (x i)) *
    (if w then |(D.graph u).F D.e (x (G.left D.e), x (G.right D.e))| else 1) *
    ‖Atom.star G (D.graph u).μ (fun i a => ((D.graph u).σ i a : ℂ))
      (fun e a => ((D.graph u).F e a : ℂ)) r x‖^2

theorem outerRow_nonneg (u : Parameter V) : 0 ≤ D.outerRow r omitV w u := by
  refine sum_nonneg fun x _ => mul_nonneg (mul_nonneg
    (prod_nonneg fun i _ => ?_) ?_) (sq_nonneg _)
  · split
    · positivity
    exact (D.graph u).nonneg _ _
  split <;> positivity

theorem outerRow_measurable : Measurable (D.outerRow r omitV w) := by
  unfold outerRow
  refine Finset.measurable_fun_sum _ fun x _ => Measurable.fun_mul
    (Measurable.fun_mul (Finset.measurable_fun_prod _ fun i _ => ?_) ?_) ?_
  · by_cases hi : i ∈ omitV
    · simp only [ite_eq_left hi]; exact measurable_const
    · simp only [ite_eq_right hi]; exact D.graph_μ_measurable i _
  · cases w
    · exact measurable_const
    · simpa only [Real.norm_eq_abs, ite_true, ↓reduceIte] using (D.graph_F_measurable D.e (x (G.left D.e), x (G.right D.e))).norm
  refine Measurable.pow_const (Measurable.norm ?_) _
  unfold Atom.star Atom.line
  refine Finset.measurable_fun_sum _ fun a _ => Measurable.fun_mul
    ((Complex.measurable_ofReal.comp (D.graph_μ_measurable r a)).fun_mul
      (Complex.measurable_ofReal.comp (D.graph_σ_measurable r a))) ?_
  refine Finset.measurable_fun_prod _ fun e _ => ?_
  by_cases he : Atom.meets G r e
  · simp only [ite_eq_left he, Atom.val]
    exact Complex.measurable_ofReal.comp (D.graph_F_measurable e _)
  · simp only [ite_eq_right he]; exact measurable_const

end Entangled.ContinuousGrid.WindowData
