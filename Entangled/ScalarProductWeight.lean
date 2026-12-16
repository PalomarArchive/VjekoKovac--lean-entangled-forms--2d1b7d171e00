module

public import Entangled.ScalarWide

@[expose] public section

/-!
# Scalar products with a fixed distinguished edge

The choice of this edge and of the cutoff is made globally. They may be
kept fixed as the martingales vary with an auxiliary continuous variable.
This permits subsequent integration before choosing the cutoff.
-/
noncomputable section
namespace Entangled
open Finset Real

variable {E D : Type} [Fintype E] [Fintype D]

/-- A support-sensitive estimate for a finite product on the whole tree.
Cancellation is expressed by the local variance bound at each active edge. -/
theorem scalar_product_weighted
    (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d) (hp : ∀ t, ∑ d, w t d = 1)
    (i : E) (act : E → Prop)
    (hact : ∀ i, ∃ j, j ≠ i ∧ act j)
    (u : E → List D → ℝ) (a : E → List D → ℂ) (R : E → List D → ℝ) (r : List D → ℝ)
    (ha : ∀ i t, ‖a i t‖ ≤ u i t) (hu : ∀ i t, u i t ≤ 1)
    {K : ℝ} (hK : 1 ≤ K) (hg : ∀ i t d, u i (d :: t) ≤ K * u i t)
    (hmu : ∀ i t, ∑ d, w t d * u i (d :: t) = u i t)
    (hma : ∀ i t, ∑ d, w t d • a i (d :: t) = a i t)
    (h₀ : ∀ i t, 0 ≤ R i t) (hR : ∀ i t, R i t ≤ u i t)
    (hvar : ∀ i, act i → ∀ t,
      R i t ^ 2 ≤ ∑ d, w t d * ‖a i (d :: t) - a i t‖^2)
    (hr₀ : ∀ t, 0 ≤ r t) (hr : ∀ t, r t ≤ ∏ i, R i t) (N : ℕ)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∑ k ∈ range N, level w k [] r ≤
      (scalarCost K * log (4/c)) * u i [] + (2*c)*∑ e, u e [] := by
  classical
  obtain ⟨j, hji, hj⟩ := hact i
  have hcN (s : E) : c * u s [] ≤ c * ∑ e, u e [] :=
    mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun e ↦ u e []) (fun e _ ↦ (h₀ e []).trans (hR e [])) (mem_univ s))
      hc.le
  have hlog := scalar_log hc hc1
  have hcost : 2 ≤ scalarCost K := by unfold scalarCost; linarith
  have hlog₀ := zero_lt_one.trans_le hlog
  have hprod (t : List D) (s : Finset E) : r t ≤ ∏ g ∈ s, R g t :=
    (hr t).trans (prod_le_prod_of_subset_of_le_one₀ (subset_univ _)
      (fun g _ ↦ h₀ g t) (fun g _ _ ↦ (hR g t).trans (hu g t)))
  by_cases hi' : act i
  · have hcharge (t : List D) : r t ^ 2 ≤
        (∑ d, w t d * ‖a i (d :: t) - a i t‖^2) *
        (∑ d, w t d * ‖a j (d :: t) - a j t‖^2) := by
      have h := hprod t {i,j}
      rw [prod_pair hji.symm] at h
      refine (pow_le_pow_left₀ (hr₀ t) h 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul (hvar i hi' t) (hvar j hj t) (sq_nonneg _)
        ((sq_nonneg _).trans (hvar i hi' t))
    refine (scalar_tree w hw hp (u i) (u j) (a i) (a j) r (ha i) (ha j) (hu i) (hu j)
      hK (hg i) (hmu i) (hmu j) (hma i) (hma j) hcharge N hc hc1).trans ?_
    exact add_le_add le_rfl
      (by linarith only [hcN j])
  · obtain ⟨k, hkj, hk⟩ := hact j
    have hki : k ≠ i := fun h ↦ hi' (h ▸ hk)
    have hcharge (t : List D) : r t ≤ u i t *
        ((∑ d, w t d * ‖a j (d :: t) - a j t‖^2) +
         (∑ d, w t d * ‖a k (d :: t) - a k t‖^2)) := by
      have h := hprod t {i,j,k}
      rw [prod_insert (by simp [hji.symm, hki.symm]), prod_pair hkj.symm] at h
      refine h.trans (mul_le_mul (hR i t) ?_ (mul_nonneg (h₀ j t) (h₀ k t))
        ((h₀ i t).trans (hR i t)))
      apply le_trans _ (add_le_add (hvar j hj t) (hvar k hk t))
      nlinarith [sq_nonneg (R j t - R k t)]
    refine (wide_tree w hw hp (u i) (u j) (u k) (a j) (a k) r (ha j) (ha k)
      (fun t ↦ (h₀ i t).trans (hR i t)) (hu i) (hu j) (hu k)
      (hmu i) (hmu j) (hmu k) (hma j) (hma k) hcharge N hc hc1).trans ?_
    have h₂ : 2 * log (4/c) * u i [] ≤ scalarCost K * log (4/c) * u i [] :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hlog₀.le)
        ((h₀ i []).trans (hR i []))
    linarith only [h₂, hcN j, hcN k]

end Entangled
