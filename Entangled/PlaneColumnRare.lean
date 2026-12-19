module

public import Entangled.PlaneColumnIntegral

/-!
# Ordered column pairs at the distinguished edge

The exceptional column a contributes twice in the ordered sum. The
ordinary pairs are also kept ordered. With |wᵢⱼ| ≤ W the coefficient
M = 4W in the resolvent lemma leaves half of its pure second derivative
available for the heat inequality. No ordering of the vertices is used.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open MeasureTheory Finset

variable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {r a : V} {s : Finset V} {w Q : Ω → V → V → ℝ} {M A C W : ℝ}

def pairCost (a : V) (s : Finset V) (Q : V → V → ℝ) :=
  (∑ i ∈ s, |Q a i|) + ∑ u ∈ s.offDiag, |Q u.1 u.2|

omit [Fintype V] in
private theorem offDiag_sum (s : Finset V) (F : V → V → ℝ) :
    (∑ u ∈ s.offDiag, F u.1 u.2) = ∑ i ∈ s, ∑ j ∈ s.erase i, F i j := by
  have he : s.offDiag = (s ×ˢ s).filter fun z => z.2 ≠ z.1 := by
    ext x
    simp [and_assoc, ne_comm]
  rw [he, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  have h : s.erase i = s.filter (fun j => j ≠ i) := by ext; simp [and_comm]
  rw [h, sum_filter]

omit [Fintype V] in
private theorem offDiag_insert_sum (ha : a ∉ s) (Q : V → V → ℝ)
    (hs : ∀ j ∈ s, Q j a = Q a j) :
    (∑ u ∈ (insert a s).offDiag, |Q u.1 u.2|) ≤ 2 * pairCost a s Q := by
  have hn : 0 ≤ ∑ u ∈ s.offDiag, |Q u.1 u.2| := sum_nonneg fun _ _ => abs_nonneg _
  have hx : Disjoint (s.offDiag ∪ {a} ×ˢ s) (s ×ˢ {a}) := by
    refine disjoint_left.mpr fun z hz hm => ?_
    have he := mem_singleton.mp (mem_product.mp hm).2
    exact ha (he ▸ (mem_union.mp hz).elim (fun h => (mem_offDiag.mp h).2.1)
      (fun h => (mem_product.mp h).2))
  have hy : Disjoint s.offDiag ({a} ×ˢ s) := by
    refine disjoint_left.mpr fun z hz hm => ?_
    exact ha ((mem_singleton.mp (mem_product.mp hm).1) ▸ (mem_offDiag.mp hz).1)
  have he : (∑ j ∈ s, |Q j a|) = ∑ j ∈ s, |Q a j| :=
    sum_congr rfl fun j hj => congrArg abs (hs j hj)
  rw [offDiag_insert ha, sum_union hx, sum_union hy, sum_product, sum_product,
    sum_singleton, pairCost]
  simp only [sum_singleton, he]
  linarith only [hn]

theorem rare_columns (w Q : V → V → ℝ) (hw : ∀ i j, |w i j| ≤ W)
    (hW : 0 ≤ W) (ha : a ≠ r) (hs : s ⊆ univ.erase r) (ha' : a ∉ s)
    (hsym : ∀ j ∈ s, Q j a = Q a j) (hq : ∀ i, 0 ≤ Q i i)
    (hz : ∀ i j, i ≠ r → j ≠ r → i ≠ j →
      Q i j ≠ 0 → i ∈ insert a s ∧ j ∈ insert a s)
    {B : ℝ} (hb : -B ≤ Q a a - (4 * W) * pairCost a s Q) :
    -(B/2) ≤ (∑ i ∈ univ.erase r, Q i i)/2 + cross r w Q := by
  have he : cross r w Q = ∑ u ∈ (insert a s).offDiag, w u.1 u.2 * Q u.1 u.2 := by
    rw [cross, ← offDiag_sum _ (fun i j => w i j * Q i j)]
    have hi : insert a s ⊆ univ.erase r := insert_subset (mem_erase.mpr ⟨ha, mem_univ _⟩) hs
    symm
    apply sum_subset (show (insert a s).offDiag ⊆ (univ.erase r).offDiag from
      fun _ h => mem_offDiag.mpr ⟨hi (mem_offDiag.mp h).1,hi (mem_offDiag.mp h).2.1,
        (mem_offDiag.mp h).2.2⟩)
    intro z h h'
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    suffices Q z.1 z.2 = 0 by rw [this, mul_zero]
    by_contra ht
    obtain ⟨ha,hb⟩ := hz z.1 z.2 (mem_erase.mp h₁).1 (mem_erase.mp h₂).1 h₃ ht
    exact h' (mem_offDiag.mpr ⟨ha,hb,h₃⟩)
  have hc : -(cross r w Q) ≤ W * (2 * pairCost a s Q) := by
    rw [he, ← sum_neg_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (offDiag_insert_sum ha' Q hsym) hW)
    rw [mul_sum]
    refine sum_le_sum fun u _ => (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw _ _) (abs_nonneg _)
  have hd := single_le_sum (f := fun i => Q i i) (fun i _ => hq i)
    (mem_erase.mpr ⟨ha, mem_univ a⟩)
  linarith only [hd,hb,hc]

theorem Diagonal.add {f g : Ω → ℝ} (hf : Diagonal μ f A) (hg : Diagonal μ g M) :
    Diagonal μ (fun x => f x + g x) (A + M) := by
  refine ⟨?_, hf.integrable.add hg.integrable, ?_⟩
  · filter_upwards [hf.nonneg,hg.nonneg] with x hx hy
    exact add_nonneg hx hy
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.bound hg.bound

theorem Budget.rare_row (h : Budget μ r w Q M) (B : V → Ω → ℝ)
    (hB : ∀ i, Diagonal μ (B i) A) (hf : AEStronglyMeasurable (fun x => Q x r r) μ)
    (hq : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Q x i i)
    (hw : ∀ᵐ x ∂μ, ∀ i j, |w x i j| ≤ W) (hW : 0 ≤ W) (hc : 0 ≤ C)
    (ha : a ≠ r) (hs : s ⊆ univ.erase r) (ha' : a ∉ s)
    (hsym : ∀ᵐ x ∂μ, ∀ j ∈ s, Q x j a = Q x a j)
    (hz : ∀ᵐ x ∂μ, ∀ i j, i ≠ r → j ≠ r → i ≠ j →
      Q x i j ≠ 0 → i ∈ insert a s ∧ j ∈ insert a s)
    (hb : ∀ᵐ x ∂μ, -(C * (B a x + ∑ i ∈ s, B i x)) ≤
      Q x a a - (4 * W) * pairCost a s (Q x)) :
    Diagonal μ (fun x => Q x r r) (2 * (M + C/2 * (A + s.card * A))) := by
  refine h.absorb (by positivity)
    ((hB a).add (Diagonal.total (s := s) (fun i _ => hB i))) hf
    (hq.mono fun _ hx => hx r) ?_
  filter_upwards [hq, hw, hsym, hz, hb] with x h₁ h₂ h₃ h₄ h₅
  rw [div_mul_eq_mul_div]
  exact rare_columns _ _ h₂ hW ha hs ha' h₃ h₁ h₄ h₅

end Entangled.ContinuousGrid.Column
