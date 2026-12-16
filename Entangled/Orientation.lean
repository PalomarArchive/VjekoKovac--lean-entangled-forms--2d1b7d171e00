module

public import Entangled.Matching

@[expose] public section

/-! Changing endpoint order transports the law and the inputs simultaneously. -/
noncomputable section
namespace Entangled
open MeasureTheory
open scoped ENNReal

variable {V E : Type} [DecidableEq V] [Fintype E]

def orient (G : Graph V E) (i : V) : Graph V E where
  left e := if G.right e = i then G.right e else G.left e
  right e := if G.right e = i then G.left e else G.right e
  distinct e := by
    split
    · exact (G.distinct e).symm
    · exact G.distinct e
  simple := by
    have hh : (fun e => ({if G.right e = i then G.right e else G.left e,
        if G.right e = i then G.left e else G.right e} : Set V)) =
        fun e => {G.left e, G.right e} := by
      funext e
      split
      · exact Set.pair_comm _ _
      · rfl
    rw [hh]
    exact G.simple
  incident j := by
    obtain ⟨e, he⟩ := G.incident j
    use e
    split
    · exact he.symm
    · exact he
  many := G.many

def reinput (G : Graph V E) (i : V) (F : E → Plane → ℂ) (e : E) : Plane → ℂ :=
  if G.right e = i then F e ∘ Prod.swap else F e

theorem orient_product (G : Graph V E) (i : V) (F : E → Plane → ℂ) :
    graphProduct (orient G i) (reinput G i F) = graphProduct G F := by
  funext x
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : G.right e = i <;> simp [reinput, orient, edge, h]

theorem orient_left (G : Graph V E) (i : V) (e : E) (h : i ∈ ({G.left e,G.right e} : Set V)) :
    (orient G i).left e = i := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  by_cases he : G.right e = i
  · simp [orient, he]
  · simp [orient, he, (h.resolve_right (Ne.symm he)).symm]

theorem orient_selected (G : Graph V E) (i : V) (P : Set V) (hp : Selected G P) :
    Selected (orient G i) P := by
  intro e
  simp only [orient]
  split
  · rw [Set.pair_comm]; exact hp e
  · exact hp e

variable [Fintype V] {q : ℕ}

theorem orient_law (G : Graph V E) (i : V) (w : Path V q → Digit V q → ℝ)
    (hw : Law G w) : Law (orient G i) w := by
  refine ⟨hw.nonneg, hw.prob, ?_⟩
  rintro t e ⟨k,l⟩
  by_cases he : G.right e = i
  · simpa only [orient, he, ↓reduceIte, Prod.mk.injEq, and_comm] using hw.pair t e (l,k)
  · simpa only [orient, he, ↓reduceIte] using hw.pair t e (k,l)

theorem orient_transfer (G : Graph V E) (i : V) (p : E → ℝ)
    (h : TheoremOne (orient G i) q p) : TheoremOne G q p := by
  intro hq hp
  obtain ⟨C,hC,h⟩ := h hq hp
  refine ⟨C,hC,?_⟩
  intro P hP w hw σ hs F hF
  have := cell_probability 0 zero_lt_one
  have hm : MeasurePreserving Prod.swap square square := Measure.measurePreserving_swap
  have hin : Inputs p (reinput G i F) square := by
    intro e
    unfold reinput
    split
    · exact (hF e).comp_measurePreserving hm
    · exact hF e
  have hn : normProduct p (reinput G i F) square = normProduct p F square := by
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold reinput
    split
    · exact eLpNorm_comp_measurePreserving (hF e).aestronglyMeasurable hm
    · rfl
  have h' := h P (orient_selected G i P hP) w (orient_law G i w hw) σ hs _ hin
  rw [hn] at h'
  have hc : boxCost (orient G i) σ (reinput G i F) = boxCost G σ F := by
    funext t
    rw [boxCost, boxCost, orient_product]
  simpa only [dyadic, hc] using h'

theorem two_edges_of_adjacent (G : Graph V E) (q : ℕ) (hcard : Fintype.card E = 2)
    (ha : ∀ (H : Graph V E) (e f : E), e ≠ f → (∀ g, g = e ∨ g = f) →
      H.left e = H.left f → TheoremOne H q (fun _ => 2)) :
    TheoremOne G q (fun _ => 2) := by
  classical
  obtain ⟨e,f,hne,hef⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset E).card = 2 by simp [hcard])
  have hall (g : E) : g = e ∨ g = f := by
    simpa [hef] using (Finset.mem_univ g)
  by_cases hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f}
  · exact matching G e f hne hall hd q
  obtain ⟨i, hi, hj⟩ := Set.not_disjoint_iff.mp hd
  exact orient_transfer G i _ (ha _ e f hne hall ((orient_left G i e hi).trans (orient_left G i f hj).symm))

end Entangled
