module

public import Entangled.GraphHighBase
public import Entangled.GraphPairRows

/-!
# The high-mode square bounds in §3.4

The two positions of the distinguished edge use the same coefficient.
An edge internal to the triangle occurs in both star kernels. In the
one-vertex case its modulus remains as the exterior weight at t.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData

open Atom.Triangle Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β : ℝ} {r s t : V}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

theorem highA_test (hr : r ∈ P) (he : touch G r D.e) (hs : ¬ touch G s D.e)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Column.Diagonal (D.law a b β) (D.highA he hs hrt)
      (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  rw [D.highA_eq he hs hrt hrs hst]
  exact D.outerRow_integral S hτ hm hn hS hL ha hab hβ hr {r} false
    (high_omitted G r) (by simp)

theorem highC_test (ht : t ∈ P) (he : touch G r D.e) (hs : ¬ touch G s D.e)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Column.Diagonal (D.law a b β) (D.highC he hs hrt)
      (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  rw [D.highC_eq he hs hrt hrs hst]
  exact D.outerRow_integral S hτ hm hn hS hL ha hab hβ ht {t}
    (decide (¬ touch G t D.e)) (high_omitted G t) (D.high_away t)

end Entangled.ContinuousGrid.WindowData
