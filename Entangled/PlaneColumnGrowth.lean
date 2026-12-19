module

public import Entangled.PlaneColumnDom
public import Entangled.PlaneIBPGrowth

/-!
# Local domination and integration by parts for trace logarithms

A nonempty block is charged to any one of its incident edges. When
there are two blocks these edges can be chosen independently.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Column Spectral Transport Matrix Real
open scoped Matrix.Norms.Elementwise

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} (A : IncidentBlock G r I) (B : IncidentBlock G r J)
    (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    {δ a t : ℝ}

omit [Fintype V] in
theorem starOperator_jet (i : I) (ht : 0 < t) (p : V → ℝ)
    {X : ℝ → ℝ → V → Fin (m+2) → ℝ} (hx : Roots n m t p (rootCost D.τ) X) :
    Jet (fun s u => D.starOperator A (D.data (t,p)) (X s u))
      (productSize I (rootCost D.τ) * √(boundedPair n m t (p r) (p (A.other i)))) := by
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  have hf : ∀ j x y, |D.starKernel A (D.data (t,p)) j x y| ≤ 1 := by
    rw [D.starKernel_data A ht p]
    exact A.kernel_bound W (le_refl D.K) D.unit
  refine product_jet ht (rootCost_nonneg _) hx hf r A.other i ?_ ?_
  · intro y
    cases y using Fin.cases <;>
      simp [starKernel, IncidentBlock.raw, shiftInput, pad]
  · intro x
    cases x using Fin.cases <;>
      simp [starKernel, IncidentBlock.raw, shiftInput, pad]

def star_growth (i : I) (hL : Transverse G L) (hn : 0 < n) (ha : 0 < a) (b : ℝ)
    (hβ : 0 < β) (hd : 0 < δ) :
    (D.model r β hα (D.starFunctional A δ)).Growth a b := by
  let T := D.model r β hα (D.starFunctional A δ)
  have he := D.log_domination r β hα hn hd (productSize_nonneg I (rootCost_nonneg D.τ))
    (fun t p => boundedPair n m t (p r) (p (A.other i))) (D.starOperator A)
    (fun t p ht => ⟨boundedPair_nonneg n m ht _ _, (pair_le_one n m ht _ _).trans one_le_two⟩)
    (D.admissible_star A β hα hn hd)
    (fun t p ht _ hx => D.starOperator_jet A i ht p hx)
  exact T.growth_pair hL (show Joined G r (A.other i) from ⟨A.edge i,(A.endpoints i).symm⟩)
    n m hn ha b hβ he.choose he.choose_spec

def join_growth (i : I) (j : J) (hL : Transverse G L) (hn : 0 < n) (ha : 0 < a) (b : ℝ)
    (hβ : 0 < β) (hd : 0 < δ) :
    (D.model r β hα (D.joinFunctional A B δ)).Growth a b := by
  let T := D.model r β hα (D.joinFunctional A B δ)
  let v : Bool → V := fun q => if q then A.other i else B.other j
  have hj : ∀ k, Joined G r (v k) := by
    rintro (_|_)
    · exact ⟨B.edge j, (B.endpoints j).symm⟩
    · exact ⟨A.edge i, (A.endpoints i).symm⟩
  let E (t : ℝ) (p : V → ℝ) := ∑ k, boundedPair n m t (p r) (p (v k))
  have hs (t p) (ht : 0 < t) : E t p ∈ Icc (0:ℝ) 2 := by
    simp only [E, Fintype.sum_bool]
    exact ⟨add_nonneg (boundedPair_nonneg n m ht _ _) (boundedPair_nonneg n m ht _ _),
      (add_le_add (pair_le_one n m ht _ _) (pair_le_one n m ht _ _)).trans (by norm_num)⟩
  have h₁ := productSize_nonneg I (rootCost_nonneg D.τ)
  have h₂ := productSize_nonneg J (rootCost_nonneg D.τ)
  have he := D.log_domination r β hα hn hd (add_nonneg h₁ h₂) E
    (fun W X => (D.starOperator A W X).fromCols (D.starOperator B W X)) hs
    (D.admissible_join A B β hα hn hd) (by
      intro t p ht X hx
      refine (D.starOperator_jet A i ht p hx).join (D.starOperator_jet B j ht p hx)
        (mul_le_mul (le_add_of_nonneg_right h₂) (sqrt_le_sqrt ?_) (sqrt_nonneg _)
          (add_nonneg h₁ h₂))
        (mul_le_mul (le_add_of_nonneg_left h₁) (sqrt_le_sqrt ?_) (sqrt_nonneg _)
          (add_nonneg h₁ h₂))
      · rw [show E t p = _ from Fintype.sum_bool _]
        exact le_add_of_nonneg_right (boundedPair_nonneg n m ht _ _)
      · rw [show E t p = _ from Fintype.sum_bool _]
        exact le_add_of_nonneg_left (boundedPair_nonneg n m ht _ _))
  exact T.growth_product hL r v hj n m hn ha b hβ he.choose he.choose_spec

end Entangled.ContinuousGrid.WindowData
