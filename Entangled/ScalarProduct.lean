module

public import Entangled.ScalarWide

@[expose] public section

/-!
# Products of bounded scalar responses

At least two factors must have cancellation. If the edge of smallest
support has cancellation, we use the scalar Bellman inequality with two
reciprocal weights. Otherwise, two other edges provide cancellation and
both of their variances are multiplied by the same small density.
-/
noncomputable section
namespace Entangled
open Finset Real

variable {E D : Type} [Fintype E] [Fintype D] [Nonempty E]

/-- A support-sensitive estimate for a finite product on the whole tree.
Cancellation is expressed by the local variance bound at each active edge. -/
theorem scalar_product
    (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d) (hp : ∀ t, ∑ d, w t d = 1)
    (n : E → ℝ) (hn : ∀ i, 0 < n i) (act : E → Prop)
    (hact : ∀ i, ∃ j, j ≠ i ∧ act j)
    (u : E → List D → ℝ) (a : E → List D → ℂ) (R : E → List D → ℝ) (r : List D → ℝ)
    (ha : ∀ i t, ‖a i t‖ ≤ u i t) (hu : ∀ i t, u i t ≤ 1) (hroot : ∀ i, u i [] ≤ n i)
    {K : ℝ} (hK : 1 ≤ K) (hg : ∀ i t d, u i (d :: t) ≤ K * u i t)
    (hmu : ∀ i t, ∑ d, w t d * u i (d :: t) = u i t)
    (hma : ∀ i t, ∑ d, w t d • a i (d :: t) = a i t)
    (h₀ : ∀ i t, 0 ≤ R i t) (hR : ∀ i t, R i t ≤ u i t)
    (hvar : ∀ i, act i → ∀ t,
      R i t ^ 2 ≤ ∑ d, w t d * ‖a i (d :: t) - a i t‖^2)
    (hr₀ : ∀ t, 0 ≤ r t) (hr : ∀ t, r t ≤ ∏ i, R i t) (N : ℕ) :
    ∑ k ∈ range N, level w k [] r ≤ (scalarCost K + 2) * restrictedCost 1 n := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty n
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' univ_nonempty n
  obtain ⟨j, hji, hj⟩ := hact i
  have hmax (s : E) : u s [] ≤ n l :=
    (hroot s).trans ((le_sup' n (mem_univ s)).trans_eq hl)
  let c := n i / n l
  have hc : 0 < c := div_pos (hn i) (hn l)
  have hc1 : c ≤ 1 := (div_le_one (hn l)).mpr (hi.symm.trans_le (inf'_le n (mem_univ l)))
  have hlog := scalar_log hc hc1
  have hcM : c * n l = n i := div_mul_cancel₀ _ (hn l).ne'
  have hcN (s : E) : c * u s [] ≤ n i :=
    (mul_le_mul_of_nonneg_left (hmax s) hc.le).trans_eq hcM
  have hcost : 2 ≤ scalarCost K := by unfold scalarCost; linarith
  have hlog₀ := zero_lt_one.trans_le hlog
  have hnonneg : 0 ≤ scalarCost K * Real.log (4/c) :=
    mul_nonneg (zero_le_two.trans hcost) hlog₀.le
  have herr : n i ≤ log (4/c) * n i := by
    simpa using mul_le_mul_of_nonneg_right hlog (hn i).le
  have hprod (t : List D) (s : Finset E) : r t ≤ ∏ g ∈ s, R g t :=
    (hr t).trans (prod_le_prod_of_subset_of_le_one₀ (subset_univ _)
      (fun g _ ↦ h₀ g t) (fun g _ _ ↦ (hR g t).trans (hu g t)))
  apply le_trans (b := (scalarCost K * log (4/c)) * n i + 2 * n i)
  · by_cases hi' : act i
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
      exact add_le_add (mul_le_mul_of_nonneg_left (hroot i) hnonneg)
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
      have h₂ : 2 * log (4/c) * u i [] ≤ scalarCost K * log (4/c) * n i :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcost hlog₀.le) (hroot i)
          ((h₀ i []).trans (hR i [])) hnonneg
      linarith only [h₂, hcN j, hcN k]
  · have hratio : 4 * (n l / n i) = 4/c := by rw [div_eq_mul_inv 4 c, inv_div]
    simp only [restrictedCost, hi, hl, hratio, Real.rpow_one]
    linarith only [herr]

end Entangled
