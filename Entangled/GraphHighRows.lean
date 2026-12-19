module

public import Entangled.GraphHighFactor
public import Entangled.GraphPairOuter

/-!
# Single-row sums on the full graph

The remaining dummy variable is the central index of the star.
Graph simplicity and distinct endpoints ensure that this index is
never one of its own neighbours. The exterior weight is allowed
exactly when the central index avoids the distinguished edge.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData

open Atom.Triangle Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m)

theorem high_outer (r : V) (w : Bool) (u : Parameter V) :
    High.outer G (D.graph u).μ (D.graph u).σ (D.graph u).F r
      (fun x => if w then |edgeVal G (D.graph u).F x D.e| else 1) =
      D.outerRow r {r} w u := by
  simp only [High.outer, High.row, outerRow, edgeVal, Set.mem_singleton_iff]

omit [Fintype V] [DecidableEq V] in
theorem high_omitted (G : Graph V E) (r : V) :
    ∀ i ∈ ({r} : Set V), ¬ Joined G r i := by
  rintro i hi ⟨e,he⟩
  have : i = r := hi
  subst i
  have hl : G.left e ∈ ({r,r} : Set V) := by rw [he]; simp
  have hu : G.right e ∈ ({r,r} : Set V) := by rw [he]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hl hu
  exact G.distinct e (hl.trans hu.symm)

omit [Fintype V] in
theorem high_away (r : V) (hw : decide (¬ touch G r D.e) = true) :
    ¬Atom.meets G r D.e ∧ G.left D.e ∉ ({r} : Set V) ∧ G.right D.e ∉ ({r} : Set V) := by
  have hn := of_decide_eq_true hw
  exact ⟨hn, fun h => hn (.inl h), fun h => hn (.inr h)⟩

end Entangled.ContinuousGrid.WindowData
