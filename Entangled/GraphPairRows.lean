module

public import Entangled.GraphPairLocal
public import Entangled.WindowVertex

/-!
# Integrated star with arbitrary dummy coordinates

This form of the estimate also applies when the distinguished edge
meets another vertex of a selected triangle. It requires no further
hypotheses on the relative sizes of the edge tables.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Column Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def pairCoeff (G : Graph V E) (L : Forms V) :=
  (4^8)^(Fintype.card V + 1) * vertexCoeff G L

theorem pairCoeff_nonneg (G : Graph V E) (L : Forms V) : 0 ≤ pairCoeff G L :=
  mul_nonneg (by positivity) (vertexCoeff_nonneg G L)

variable [Nonempty E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β : ℝ} {r s : V}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hr : r ∈ P)

include hτ hm hn hS hL ha hab hβ hr

omit hn hS hL ha hab hr in
theorem outerRow_majorant (omitV : Set V) (w : Bool) (f : Parameter V → ℝ)
    (hp : ∀ u, D.outerRow r omitV w u ≤ (4^8)^(Fintype.card V + 1) * f u)
    (hi : (∫⁻ u, ENNReal.ofReal (f u) ∂D.law a b β) ≤
      ENNReal.ofReal (vertexCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S))) :
    Diagonal (D.law a b β) (D.outerRow r omitV w)
      (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  have hc := pairCoeff_nonneg G L
  have hu := D.H_ge_one S hτ
  have hs : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have hm' : (0:ℝ) ≤ (4^8)^(Fintype.card V + 1) := by positivity
  refine Diagonal.of_lintegral (D.outerRow_measurable r omitV w) (D.outerRow_nonneg r omitV w)
    (by rw [D.cost_five_eq S hτ hm]; positivity) ?_
  rw [pairCoeff, mul_assoc (((4:ℝ)^8)^(Fintype.card V + 1)), mul_assoc (((4:ℝ)^8)^(Fintype.card V + 1)), ENNReal.ofReal_mul hm']
  refine le_trans ?_ (mul_le_mul_right hi _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_mul hm']
  exact ENNReal.ofReal_le_ofReal (hp u)

/-- All arms at a selected vertex, with probability counting measure
on any specified non-neighbouring coordinates. -/
theorem outerRow_integral (omitV : Set V) (w : Bool)
    (hoff : ∀ i ∈ omitV, ¬Joined G r i)
    (hw : w = true → ¬Atom.meets G r D.e ∧ G.left D.e ∉ omitV ∧ G.right D.e ∉ omitV) :
    Diagonal (D.law a b β) (D.outerRow r omitV w)
      (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  classical
  let A := IncidentBlock.full G r
  have hall : A.Whole := IncidentBlock.full_whole G r
  obtain ⟨k⟩ := A.inhabited hall
  have hbasic := D.vertex_test S hτ hm hn hS hL ha hab hβ hr A k
  have hc := D.outerRow_majorant (r := r) S hτ hm hβ (a := a) (b := b) omitV w
  cases w with
  | false =>
    exact hc _ (D.outerRow_plain A omitV hall hoff) hbasic
  | true =>
    obtain ⟨hr',hl,hs⟩ := hw rfl
    by_cases h : ∃ i, A.other i = G.left D.e
    · obtain ⟨i,hi⟩ := h
      by_cases h' : ∃ j, A.other j = G.right D.e
      · obtain ⟨j,hj⟩ := h'
        have hji : j ≠ i := fun hji =>
          G.distinct D.e (hi.symm.trans ((congrArg A.other hji.symm).trans hj))
        let l : {j // j ≠ i} := ⟨j,hji⟩
        have hne (t) : A.edge t ≠ D.e := fun he => hr' (he ▸ A.incident t)
        refine hc _ (D.outerRow_cross A omitV hall hoff hne i l hi hj) ?_
        exact (D.exterior_pair_test S hτ hm hn hS hL ha hab hβ hr (A.single i) (A.rest i)
          () l (A.rest_disjoint i) hi hj).trans
          (ENNReal.ofReal_le_ofReal (D.vertex_cost S hτ hm hβ).2.1)
      exact hc _ (D.outerRow_right A omitV hall hoff hs (fun j hj => h' ⟨j,hj⟩)) hbasic
    exact hc _ (D.outerRow_left A omitV hall hoff hl (fun i hi => h ⟨i,hi⟩)) hbasic

end Entangled.ContinuousGrid.WindowData
