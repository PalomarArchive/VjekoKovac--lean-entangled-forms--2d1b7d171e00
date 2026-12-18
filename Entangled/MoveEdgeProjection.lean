module

public import Entangled.MoveEdgeLocal

/-!
# Projection at all reference variances

The unweighted term with coefficient τ in the size argument of §4.3
has an exact plane integral. The same calculation applies to the absolute
distinguished input. We use the affine projection from ShiftProjection.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset
open scoped ENNReal

variable {V E : Type} [Fintype E]

theorem variance_product_projection (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (f : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (F : Fin (m+2) → Fin (m+2) → ℝ) (hzero : ∀ b, F 0 b = 0)
    (hzero' : ∀ a, F a 0 = 0) :
    let T (z : Plane) := ∑ a, varianceMass n m α t (center L z + y) (G.left f) a *
      ∑ b, varianceMass n m α t (center L z + y) (G.right f) b * F a b
    Integrable T ∧ (∫ z, T z) = |(LinearMap.det (edgeMap G L f))⁻¹| *
      ((∑ x : Fin (m+1) × Fin (m+1), F x.1.succ x.2.succ) * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2) := by
  intro T
  let H (x : Fin (m+1) × Fin (m+1)) (z : Plane) :=
    varianceMass n m α t (center L z + y) (G.left f) x.1.succ *
      varianceMass n m α t (center L z + y) (G.right f) x.2.succ
  have he : T = fun z => ∑ x, H x z * F x.1.succ x.2.succ := by
    funext z
    unfold T
    rw [Fin.sum_univ_succ, Fintype.sum_prod_type]
    simp only [hzero, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ, hzero', mul_zero, zero_add, Finset.mul_sum]
    simp only [H, mul_assoc]
  have hs (i : V) : 0 < α i * t^2 := mul_pos (zero_lt_one.trans_le (hα i).1) (by positivity)
  have hp (x : Fin (m+1) × Fin (m+1)) :
      Integrable (H x) ∧ (∫ z, H x z) =
        |(LinearMap.det (edgeMap G L f))⁻¹| * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 := by
    simp_rw [H, varianceMass_fibre]
    exact fibre_pair_projection G L hL f y n m hn (Heat.g_integrable (hs (G.left f)))
      (Heat.g_integrable (hs (G.right f))) (Heat.g_mass (hs (G.left f))) (Heat.g_mass (hs (G.right f)))
      x.1.succ x.2.succ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
  have hi (x) (_hx : x ∈ Finset.univ) : Integrable (fun z => H x z * F x.1.succ x.2.succ) :=
    (hp x).1.mul_const _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const, (hp x).2]
  ring

theorem varianceHS_bound (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (f : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hS : ∀ i x, x ∉ S i → U i x = 0) :
    (∫⁻ z, ENNReal.ofReal (varianceHS G f n α t (center L z + y) U)) ≤
      jac G L f * ENNReal.ofReal (areas n m S f) := by
  let F (a b) := ‖shiftInput U f (a,b)‖ ^ 2
  have hz : ∀ b, F 0 b = 0 := by simp [F, shiftInput, pad]
  have hz' : ∀ a, F a 0 = 0 := by
    intro a
    cases a using Fin.cases <;> simp [F, shiftInput, pad]
  obtain ⟨hi,he⟩ := variance_product_projection G L hL f y n m hn ht α hα F hz hz'
  have hu : (∑ x : Fin (m+1) × Fin (m+1), F x.1.succ x.2.succ) ≤ ((S f).card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S f))
      (show ∀ x ∈ Finset.univ, x ∉ S f → F x.1.succ x.2.succ = 0 from
        fun x _ hx => by simp [F,shiftInput,pad,hS f x hx])]
    refine (sum_le_sum (s := S f) (fun x _ => pow_le_one₀ (norm_nonneg _)
      (shiftInput_bound hU f (x.1.succ,x.2.succ)) (n := 2))).trans_eq ?_
    simp
  have hnn : ∀ᵐ z ∂volume, 0 ≤ varianceHS G f n α t (center L z + y) U :=
    ae_of_all _ fun z => varianceHS_nonneg G f n hα ht _ U
  change Integrable (fun z => varianceHS G f n α t (center L z + y) U) at hi
  change (∫ z, varianceHS G f n α t (center L z + y) U) = _ at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, he, jac,
    ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu (sq_nonneg _))) _

end Entangled.ContinuousGrid
