module

public import Entangled.Orientation
public import Entangled.Adjacent

@[expose] public section

/-! Theorem 1 at (2,2), with no restriction on edge order or incidence. -/
noncomputable section
namespace Entangled
open MeasureTheory
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

theorem two_edge_bound (G : Graph V E) (hcard : Fintype.card E = 2)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) :
    dyadic G w σ F ≤ ∏ i, eLpNorm (F i) 2 square := by
  classical
  obtain ⟨e,f,hne,hef⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset E).card = 2 by simp [hcard])
  have hall (g : E) : g = e ∨ g = f := by simpa [hef] using (Finset.mem_univ g)
  rw [hef, Finset.prod_pair hne]
  by_cases hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f}
  · exact matching_bound G e f hne hall hd hq P hP w hw σ hs F hF
  obtain ⟨i, hi, hj⟩ := Set.not_disjoint_iff.mp hd
  have := cell_probability 0 zero_lt_one
  have hm : MeasurePreserving Prod.swap square square := Measure.measurePreserving_swap
  have hin (j : E) : MemLp (reinput G i F j) 2 square := by
    unfold reinput
    split
    · exact (hF j).comp_measurePreserving hm
    · exact hF j
  have hn (j : E) : eLpNorm (reinput G i F j) 2 square = eLpNorm (F j) 2 square := by
    unfold reinput
    split
    · exact eLpNorm_comp_measurePreserving (hF j).aestronglyMeasurable hm
    · rfl
  have hc : boxCost (orient G i) σ (reinput G i F) = boxCost G σ F := by
    funext t
    rw [boxCost, boxCost, orient_product]
  have h := adjacent_bound (orient G i) e f hne hall
    ((orient_left G i e hi).trans (orient_left G i f hj).symm)
    hq P (orient_selected G i P hP) w (orient_law G i w hw) σ hs _ hin
  simpa only [dyadic, hc, hn] using h

theorem two_edge_theorem (G : Graph V E) (hcard : Fintype.card E = 2) (q : ℕ) :
    TheoremOne G q (fun _ => 2) :=
  two_edges_of_adjacent G q hcard fun H => adjacent H q

end Entangled
