module

public import Entangled.AtomSplit

/-!
# Marginals of the finite product masses

Summing out coordinates outside an injective list costs at most one
factor of B per coordinate. A Schur weight with an unused endpoint
can be removed first, replacing its endpoint mass by probability
counting measure. The bounds also allow zero atoms.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.PairMass
open Finset Function

variable {V X I : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
    {B : ℝ} (μ : V → X → ℝ) (v : I → V)

theorem marginal_bound (hv : Injective v) (hb : 1 ≤ B)
    (hn : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, ∑ x, μ i x ≤ B)
    (f : (I → X) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x : V → X, (∏ i, μ i (x i)) * f (fun j => x (v j))) ≤
      B ^ Fintype.card V * ∑ y : I → X, (∏ j, μ (v j) (y j)) * f y := by
  classical
  let J := {k : V // k ∉ Set.range v}
  let e : I ⊕ J ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective v hv) (Equiv.refl J)).trans
      (Equiv.sumCompl (fun k => k ∈ Set.range v))
  let p : (V → X) ≃ ((I → X) × (J → X)) :=
    (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow I J X)
  let c (z : J → X) := ∏ j, μ j.val (z j)
  have he : (∑ x : V → X, (∏ i, μ i (x i)) * f (fun j => x (v j))) =
      ∑ yz : (I → X) × (J → X), ((∏ j, μ (v j) (yz.1 j)) * c yz.2) * f yz.1 := by
    refine Fintype.sum_equiv p _ _ fun x => ?_
    rw [← e.prod_comp (fun i => μ i (x i)), Fintype.prod_sum_type]
    rfl
  have hc : ∑ z, c z ≤ B ^ Fintype.card V := by
    change (∑ z : J → X, ∏ j, μ j.val (z j)) ≤ _
    rw [← Fintype.prod_sum]
    refine le_trans (b := ∏ _j : J, B) (prod_le_prod₀
      (fun j _ => sum_nonneg fun x _ => hn j.val x) (fun j _ => hm j.val)) ?_
    rw [prod_const, card_univ]
    exact pow_le_pow_right₀ hb (Fintype.card_le_of_injective (fun j : J => j.val)
      Subtype.val_injective)
  rw [he, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm (∏ j, μ (v j) (y j)), mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (prod_nonneg fun _ _ => hn _ _) (hf y))

omit [Fintype V] in
theorem replaced_total [Nonempty X] (hb : 1 ≤ B) (hm : ∀ i, ∑ x, μ i x ≤ B)
    (k i : V) :
    (∑ x, if i = k then (Fintype.card X : ℝ)⁻¹ else μ i x) ≤ B := by
  by_cases h : i = k
  · simpa [h, nsmul_eq_mul, Fintype.card_ne_zero] using hb
  simpa [h] using hm i

/-- Integrate a Schur weight in a coordinate absent from the test. -/
theorem remove_weight [Nonempty X] (hn : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i, ∑ x, μ i x ≤ B) (hb : 1 ≤ B)
    (k : V) (hk : ∀ j, v j ≠ k) (hv : Injective v)
    (w : (V → X) → ℝ) (hw : ∀ x, ∑ a, μ k a * w (update x k a) ≤ B)
    (f : (I → X) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x : V → X, (∏ i, μ i (x i)) * w x * f (fun j => x (v j))) ≤
      B ^ (Fintype.card V + 1) * ∑ y : I → X, (∏ j, μ (v j) (y j)) * f y := by
  let ν (i : V) (x : X) := if i = k then (Fintype.card X : ℝ)⁻¹ else μ i x
  have hν (i : V) (x : X) : 0 ≤ ν i x := by
    unfold ν
    split
    · positivity
    exact hn _ _
  have h := marginal_bound ν v hv hb hν (replaced_total μ hb hm k) f hf
  have he (j : I) (x : X) : ν (v j) x = μ (v j) x := ite_eq_right (hk j)
  simp_rw [he] at h
  rw [pow_succ', mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (zero_le_one.trans hb))
  rw [Atom.split_one k, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hi (a : X) : (fun j => update x k a (v j)) = fun j => x (v j) :=
    funext fun j => update_of_ne (hk j) a x
  have hp (a : X) :
      (Fintype.card X : ℝ)⁻¹ * (∏ i, μ i (update x k a i)) =
        (∏ i, ν i (x i)) * μ k a := by
    have hu (b : ℝ) : b = ∏ i : V, if i = k then b else 1 := by simp
    rw [hu (Fintype.card X : ℝ)⁻¹, hu (μ k a), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i = k
    · subst i; simp [ν]
    simp [ν,h]
  simp_rw [Finset.mul_sum, ← mul_assoc, hp, hi, mul_assoc (∏ i, ν i (x i)) (μ k _)]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hs := mul_le_mul_of_nonneg_left (hw x) (prod_nonneg (s := univ) (fun i _ => hν i (x i)))
  exact (mul_le_mul_of_nonneg_right hs (hf _)).trans_eq (by ring)

end Entangled.ContinuousGrid.PairMass
