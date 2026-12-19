module

public import Entangled.GraphPairOuter
public import Entangled.GraphPairWeight

/-!
# Reading an incident block from the finite graph

A full star uses each incident edge once, with the original orientation
of both entries of its table. The other endpoints are distinct by
simplicity. Thus an assignment to the vertices restricts to the tuple
used by the finite row-square theorem.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Finset Function

variable {V E I : Type} [Fintype E] {G : Graph V E} {r : V}

namespace IncidentBlock

/-- All incident edges at a vertex. -/
def full (G : Graph V E) (r : V) : IncidentBlock G r {e // Atom.meets G r e} where
  edge := Function.Embedding.subtype _
  incident e := e.property

def Whole (A : IncidentBlock G r I) : Prop :=
  ∀ e, Atom.meets G r e → ∃ i, A.edge i = e

theorem full_whole (G : Graph V E) (r : V) : (full G r).Whole :=
  fun e he => ⟨⟨e,he⟩,rfl⟩

theorem inhabited (A : IncidentBlock G r I) (hw : A.Whole) : Nonempty I := by
  obtain ⟨e,h⟩ := G.incident r
  obtain ⟨i,_⟩ := hw e (h.imp Eq.symm Eq.symm)
  exact ⟨i⟩

variable [Fintype I] [DecidableEq V] (A : IncidentBlock G r I)

theorem whole_product (hw : A.Whole) (f : E → ℂ) :
    (∏ e, if Atom.meets G r e then f e else 1) = ∏ j, f (A.edge j) := by
  rw [← Finset.prod_filter]
  symm
  exact Finset.prod_bij (fun i _ => A.edge i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, A.incident i⟩)
    (fun _ _ _ _ h => A.edge.injective h)
    (fun e he => let ⟨i,hi⟩ := hw e (mem_filter.mp he).2; ⟨i,mem_univ _,hi⟩)
    (fun _ _ => rfl)

end IncidentBlock

namespace WindowData

variable {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] (A : IncidentBlock G r I)
    (omitV : Set V) (w : Bool)

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem arm_updated (u : Parameter V) (x : V → Fin (m+2)) (a : Fin (m+2)) (j : I) :
    (D.graph u).F (A.edge j) (update x r a (G.left (A.edge j)), update x r a (G.right (A.edge j))) =
      D.arm A u j a (x (A.other j)) := by
  by_cases h : G.left (A.edge j) = r
  · have h' : G.right (A.edge j) ≠ r := fun he => G.distinct _ (h.trans he.symm)
    simp [arm, IncidentBlock.other, h, h']
  · have h' := (A.incident j).resolve_left h
    simp [arm, IncidentBlock.other, h, h']

omit [Fintype V] [DecidableEq I] in
theorem whole_star_eq (hw : A.Whole) (u : Parameter V) (x : V → Fin (m+2)) :
    Atom.star G (D.graph u).μ (fun i a => ((D.graph u).σ i a : ℂ))
      (fun e a => ((D.graph u).F e a : ℂ)) r x =
    ↑(∑ a, (D.graph u).μ r a * (D.graph u).σ r a * ∏ j, D.arm A u j a (x (A.other j))) := by
  unfold Atom.star Atom.line
  push_cast
  refine sum_congr rfl fun a _ => ?_
  rw [A.whole_product hw]
  simp only [Atom.val, D.arm_updated A u x a]

open Classical in
def outerMass (u : Parameter V) (i : V) (a : Fin (m+2)) : ℝ :=
  if i ∈ omitV then (Fintype.card (Fin (m+2)) : ℝ)⁻¹ else (D.graph u).μ i a

omit [Fintype V] [DecidableEq V] in
theorem outerMass_nonneg (u : Parameter V) (i : V) (a : Fin (m+2)) :
    0 ≤ D.outerMass omitV u i a := by
  unfold outerMass
  split
  · positivity
  exact (D.graph u).nonneg _ _

omit [Fintype V] [DecidableEq V] in
theorem outerMass_total (u : Parameter V) (i : V) :
    ∑ a, D.outerMass omitV u i a ≤ 4^8 := by
  by_cases h : i ∈ omitV
  · simp only [outerMass, ite_eq_left h, sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (show (Fintype.card (Fin (m+2)) : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact (D.graph u).one
  simpa only [outerMass,ite_eq_right h] using (D.graph u).mass i

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem outerMass_eq (hoff : ∀ i ∈ omitV, ¬Joined G r i) (u : Parameter V) (j : I) :
    D.outerMass omitV u (A.other j) = (D.graph u).μ (A.other j) := by
  have hj : A.other j ∉ omitV := fun h =>
    hoff _ h ⟨A.edge j, (A.endpoints j).symm⟩
  exact funext fun _ => ite_eq_right hj

omit [DecidableEq I] in
theorem outerRow_sum (hw : A.Whole) (u : Parameter V) :
    D.outerRow r omitV w u =
    ∑ x : V → Fin (m+2), (∏ i, D.outerMass omitV u i (x i)) *
      (if w then |(D.graph u).F D.e (x (G.left D.e), x (G.right D.e))| else 1) *
      D.squareAt A u (fun j => x (A.other j)) := by
  simp only [outerRow, D.whole_star_eq A hw, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    outerMass, squareAt]

end WindowData
end Entangled.ContinuousGrid
