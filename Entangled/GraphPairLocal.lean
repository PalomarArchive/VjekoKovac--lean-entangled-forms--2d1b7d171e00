module

public import Entangled.GraphPairStar
public import Entangled.GraphPairMarginal
public import Entangled.WindowVertex

/-!
# Pointwise reduction to the two unprojected star squares

An exterior distinguished edge between two neighbours carries the
absolute kernel into the weighted Hilbert–Schmidt estimate. If an
endpoint falls outside the neighbourhood, integrating at that endpoint
first costs the Schur constant. All remaining unused coordinates cost
at most their total masses.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Function

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} [Fintype I] [DecidableEq I] (A : IncidentBlock G r I)
    (omitV : Set V) (hall : A.Whole) (hoff : ∀ i ∈ omitV, ¬Joined G r i)

include hall hoff

theorem outerRow_plain (u : Parameter V) :
    D.outerRow r omitV false u ≤ (4^8)^(Fintype.card V + 1) * D.starSquare A u := by
  have h := PairMass.marginal_bound (D.outerMass omitV u) A.other A.other_injective
    (D.graph u).one (D.outerMass_nonneg omitV u) (D.outerMass_total omitV u)
    (D.squareAt A u) (D.squareAt_nonneg A u)
  simp_rw [D.outerMass_eq A omitV hoff u] at h
  rw [D.outerRow_sum A omitV false hall u]
  simp only [Bool.false_eq_true, ite_false, mul_one]
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (D.graph u).one (Nat.le_succ _)) (D.starSquare_nonneg A u))

theorem outerRow_remove (k : V) (hk : ∀ j, A.other j ≠ k) (u : Parameter V)
    (hw : ∀ x : V → Fin (m+2), ∑ a, D.outerMass omitV u k a *
      |(D.graph u).F D.e (update x k a (G.left D.e), update x k a (G.right D.e))| ≤ 4^8) :
    D.outerRow r omitV true u ≤ (4^8)^(Fintype.card V + 1) * D.starSquare A u := by
  have h := PairMass.remove_weight (D.outerMass omitV u) A.other
    (D.outerMass_nonneg omitV u) (D.outerMass_total omitV u) (D.graph u).one k hk
    A.other_injective (fun x => |(D.graph u).F D.e (x (G.left D.e), x (G.right D.e))|)
    hw (D.squareAt A u) (D.squareAt_nonneg A u)
  simp_rw [D.outerMass_eq A omitV hoff u] at h
  rw [D.outerRow_sum A omitV true hall u]
  exact h

theorem outerRow_left (hl : G.left D.e ∉ omitV) (hk : ∀ j, A.other j ≠ G.left D.e)
    (u : Parameter V) :
    D.outerRow r omitV true u ≤ (4^8)^(Fintype.card V + 1) * D.starSquare A u := by
  refine D.outerRow_remove A omitV hall hoff _ hk u fun x => ?_
  simp only [outerMass, ite_eq_right hl, update_self, update_of_ne (G.distinct D.e).symm]
  exact (D.graph u).col _

theorem outerRow_right (hr : G.right D.e ∉ omitV) (hk : ∀ j, A.other j ≠ G.right D.e)
    (u : Parameter V) :
    D.outerRow r omitV true u ≤ (4^8)^(Fintype.card V + 1) * D.starSquare A u := by
  refine D.outerRow_remove A omitV hall hoff _ hk u fun x => ?_
  simp only [outerMass, ite_eq_right hr, update_self, update_of_ne (G.distinct D.e)]
  exact (D.graph u).row _

theorem outerRow_cross (ho : ∀ k, A.edge k ≠ D.e)
    (i : I) (j : {k // k ≠ i}) (hi : A.other i = G.left D.e) (hj : A.other j.val = G.right D.e)
    (u : Parameter V) :
    D.outerRow r omitV true u ≤ (4^8)^(Fintype.card V + 1) *
      D.exteriorSquare (A.single i) (A.rest i) () j u := by
  let w (y : I → Fin (m+2)) := |(D.graph u).F D.e (y i,y j.val)| * D.squareAt A u y
  have hw (y) : 0 ≤ w y := mul_nonneg (abs_nonneg _) (D.squareAt_nonneg A u y)
  have h := PairMass.marginal_bound (D.outerMass omitV u) A.other A.other_injective
    (D.graph u).one (D.outerMass_nonneg omitV u) (D.outerMass_total omitV u) w hw
  simp_rw [D.outerMass_eq A omitV hoff u] at h
  have hx (x : V → Fin (m+2)) : w (fun k => x (A.other k)) =
      |(D.graph u).F D.e (x (G.left D.e),x (G.right D.e))| *
        D.squareAt A u (fun k => x (A.other k)) := by simp only [w,hi,hj]
  simp_rw [hx] at h
  rw [D.outerRow_sum A omitV true hall u, ← D.weighted_starSquare A i j ho u]
  simp only [ite_true, mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (D.graph u).one (Nat.le_succ _)) ?_)
  exact sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun _ _ => (D.graph u).nonneg _ _) (hw y)

end Entangled.ContinuousGrid.WindowData
