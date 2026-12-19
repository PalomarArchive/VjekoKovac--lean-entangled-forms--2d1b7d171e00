module

public import Entangled.GraphPairRows

/-!
# The nonadjacent pair in §3.2

In the two rows extracted by the finite factorization, use probability
counting measure on the two omitted vertices. The same weight occurs
in both rows, even if the distinguished edge joins their neighbourhoods.
The arithmetic mean of the two squared row bounds gives the required
first clause of the graph test.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Column Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

section Pair
variable {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {r s : V}

def exteriorFlag (r s : V) := decide (¬(Atom.meets G r D.e ∨ Atom.meets G s D.e))

omit [Fintype V] in
theorem exteriorFlag_ok (h : D.exteriorFlag r s = true) :
    ¬Atom.meets G r D.e ∧ G.left D.e ∉ ({r,s} : Set V) ∧ G.right D.e ∉ ({r,s} : Set V) := by
  simp only [exteriorFlag, decide_eq_true_eq, not_or] at h
  refine ⟨h.1, ?_, ?_⟩
  · rintro (hr | hs)
    · exact h.1 (.inl hr)
    · exact h.2 (.inl hs)
  · rintro (hr | hs)
    · exact h.1 (.inr hr)
    · exact h.2 (.inr hs)

theorem row_outer (hne : r ≠ s) :
    D.row r s = D.outerRow r {r,s} (D.exteriorFlag r s) := by
  funext u
  let c := (Fintype.card (Fin (m+2)) : ℝ)⁻¹
  have he (k : V) : c = ∏ i : V, if i = k then c else 1 := by simp
  have hp (x : V → Fin (m+2)) :
      c ^ 2 * (∏ i, if i = r ∨ i = s then 1 else (D.graph u).μ i (x i)) =
        ∏ i, D.outerMass {r,s} u i (x i) := by
    have hc : c^2 = (∏ i : V, if i = r then c else 1) *
        (∏ i : V, if i = s then c else 1) := by rw [← he, ← he, sq]
    rw [hc, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hr : i = r
    · subst i; simp [outerMass, hne, c]
    by_cases hs : i = s
    · subst i; simp [outerMass, hne.symm, c]
    simp [outerMass, hr, hs]
  simp only [row, Atom.energy, outerRow, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Atom.outside, ← mul_assoc, ← mul_assoc, hp x]
  simp only [outerMass, Atom.val, exteriorFlag, decide_eq_true_eq, Complex.norm_real,
    Real.norm_eq_abs, ite_not]

omit [Fintype V] [DecidableEq V] in
theorem pair_omit (hns : ¬Joined G r s) : ∀ i ∈ ({r,s} : Set V), ¬ Joined G r i := by
  intro i hi
  rcases hi with h|h
  · subst i
    rintro ⟨e,he⟩
    have hl : G.left e = r := by
      have hh : G.left e ∈ ({r,r} : Set V) := he.symm ▸ Set.mem_insert _ _
      simpa using hh
    have hr : G.right e = r := by
      have hh : G.right e ∈ ({r,r} : Set V) := by rw [he]; simp
      simpa using hh
    exact G.distinct e (hl.trans hr.symm)
  · exact h ▸ hns

end Pair

variable [Nonempty E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β : ℝ} {r s : V}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hr : r ∈ P)

include hτ hm hn hS hL ha hab hβ hr

theorem pair_row (hne : r ≠ s) (hns : ¬ Joined G r s) :
    Diagonal (D.law a b β) (D.row r s)
      (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  rw [D.row_outer hne]
  exact D.outerRow_integral S hτ hm hn hS hL ha hab hβ hr _ _ (pair_omit hns) D.exteriorFlag_ok

theorem pair_test (hs : s ∈ P) (hne : r ≠ s) (hns : ¬ Joined G r s) :
    (∫⁻ u, ENNReal.ofReal ((D.row r s u + D.row s r u) / 2) ∂D.law a b β) ≤
      ENNReal.ofReal (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  have hsn : ¬ Joined G s r := by
    rintro ⟨e,he⟩
    exact hns ⟨e, (Set.pair_comm r s).trans he⟩
  have hx := D.pair_row S hτ hm hn hS hL ha hab hβ hr hne hns
  have hy := D.pair_row S hτ hm hn hS hL ha hab hβ hs hne.symm hsn
  have hz : Diagonal (D.law a b β) (fun u => (D.row r s u + D.row s r u) / 2)
      (pairCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
    refine ⟨?_, (hx.integrable.add hy.integrable).div_const _, ?_⟩
    · filter_upwards [hx.nonneg,hy.nonneg] with u hu hv
      exact div_nonneg (add_nonneg hu hv) zero_le_two
    rw [integral_div,integral_add hx.integrable hy.integrable]
    linarith only [hx.bound, hy.bound]
  exact hz.lintegral_mono (ae_of_all _ fun _ => le_rfl)

end Entangled.ContinuousGrid.WindowData
