module

public import Entangled.GraphArmsBlock
public import Entangled.GraphPairMarginal

/-!
# Marginals of the two groups of exterior arms

The left group uses coordinates of a full assignment except for one
displaced vertex. The right group uses just this vertex. In either
group, summation in variables absent from the vertex test costs at most
the same product of total mass bounds as the triangle estimate.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Arms
open Finset Atom.Triangle

variable {V E X : Type} [DecidableEq V] [Fintype E] {G : Graph V E} {r s t v : V}
    {B : ℝ} {μ : V → X → ℝ}

omit [DecidableEq V] in
theorem left_other (j : Bunch G r s t (onLeft G r v)) : other j ≠ v := by
  intro h
  apply j.property.2
  rw [onRight]
  exact ⟨Eq.mp (congrArg (fun z => touch G z j.val) h) (other_touch j),
    fun he => (other_ne j).1 (h.trans he)⟩

omit [DecidableEq V] in
theorem right_other (j : Bunch G r s t (onRight G r v)) : other j = v := by
  have hh := j.property.2
  rcases ends G hh.2.symm j.val j.property.1.1 hh.1 with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [other, IncidentBlock.other, show (group G r s t _).edge j = j.val from rfl,
      ite_eq_left hl, hr]
  · rw [other, IncidentBlock.other, show (group G r s t _).edge j = j.val from rfl,
      ite_eq_right (show G.left j.val ≠ r from fun h => hh.2 (hl.symm.trans h)), hl]

variable [Fintype V] [Fintype X] [Nonempty X] [DecidableEq E]

theorem left_bound (hB : 1 ≤ B) (hμ : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, ∑ x, μ i x ≤ B)
    (f : (Bunch G r s t (onLeft G r v) → X) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x : V → X, leftMass μ r s t v x * f (fun j => x (other j))) ≤
      cap V B * ∑ y, (∏ j, μ (other j) (y j)) * f y := by
  let ν (i : V) (x : X) := if i = v then (Fintype.card X : ℝ)⁻¹ else ρ μ r s t i x
  have hn (i : V) (x : X) : 0 ≤ ν i x := by
    unfold ν
    split
    · positivity
    · exact rho_nonneg μ hμ _ _ _ _ _
  have hx (j : Bunch G r s t (onLeft G r v)) (x : X) : ν (other j) x = μ (other j) x := by
    rw [show ν (other j) x = ρ μ r s t (other j) x from ite_eq_right (left_other j), ρ]
    exact ite_eq_right (not_or_intro (other_ne j).1
      (not_or_intro (other_ne j).2.1 (other_ne j).2.2))
  have h := PairMass.marginal_bound ν other (other_injective G r s t (onLeft G r v)) hB hn
    (PairMass.replaced_total (ρ μ r s t) hB (rho_le μ hB hm r s t) v) f hf
  simp_rw [hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (Nat.le_succ _))
    (sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hμ _ _) (hf _)))

theorem right_bound (hB : 1 ≤ B) (hμ : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, ∑ x, μ i x ≤ B)
    (f : (Bunch G r t s (onRight G r v) → X) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x : X, ρ μ r s t v x * f (fun _ => x)) ≤
      cap V B * ∑ y, (∏ j, μ (other j) (y j)) * f y := by
  let ν : Unit → X → ℝ := fun _ => ρ μ r s t v
  let g : Bunch G r t s (onRight G r v) → Unit := fun _ => ()
  have hinj : Function.Injective g := fun i j _ => other_injective G r t s _
    ((right_other i).trans (right_other j).symm)
  have he (j : Bunch G r t s (onRight G r v)) (x : X) : ν (g j) x = μ (other j) x := by
    change ρ μ r s t v x = _
    refine (congrArg (fun z => ρ μ r s t z x) (right_other j).symm).trans ?_
    rw [ρ]
    exact ite_eq_right (not_or_intro (other_ne j).1
      (not_or_intro (other_ne j).2.2 (other_ne j).2.1))
  have h := PairMass.marginal_bound ν g hinj hB (fun _ => rho_nonneg μ hμ r s t v)
    (fun _ => rho_le μ hB hm r s t v) f hf
  simp_rw [he] at h
  rw [Fintype.card_unit, pow_one] at h
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right (le_cap V hB)
    (sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hμ _ _) (hf _))))
  symm
  refine Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun k => ?_
  rw [Fintype.prod_unique]
  rfl

end Entangled.ContinuousGrid.Arms
