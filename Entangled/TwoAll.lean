module

public import Entangled.Orientation
public import Entangled.ScalarMatching
public import Entangled.Path

@[expose] public section

/-!
# The open Hölder range for every two-edge graph

The two edges are either disjoint or have a common endpoint. In the latter
case both edges may be oriented away from this endpoint because swapping
the two input coordinates preserves area, the selection and the edge law.
-/

namespace Entangled

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Theorem 1 for exactly two edges, without any condition on incidence
or endpoint order beyond the standing graph hypotheses. -/
theorem dyadic_two_all (G : Graph V E) (hcard : Fintype.card E = 2)
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p := by
  classical
  obtain ⟨e, f, hne, hef⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset E).card = 2 by simp [hcard])
  have hall (j : E) : j = e ∨ j = f := by simpa [hef] using Finset.mem_univ j
  by_cases hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f}
  · exact matching_all_p G e f hne hall hd q p
  obtain ⟨i, hi, hj⟩ := Set.not_disjoint_iff.mp hd
  exact orient_transfer G i p (adjacent_all (orient G i) q p e f hne hall
    ((orient_left G i e hi).trans (orient_left G i f hj).symm))

end Entangled
