module

public import Entangled.MoveEdgeProjection

/-!
# Uniform Hilbert–Schmidt endpoint budget for the continuous graph bound

The cone excesses are integrated using the two maximal estimates of
§6.1. The original, unweighted term has an exact projection in the
two centre coordinates of the edge in question. This proves the
size reduction of §4.3 without a power loss in K or the support ratio.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset
open scoped ENNReal

variable {V E : Type} {n m : ℕ} {t τ : ℝ} {α : V → ℝ}

private theorem axis_excess_le {U : Fin (m+2) → Fin (m+2) → ℝ}
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (n : ℕ) (p : V → ℝ) (i : V) (q : ℝ) :
    ENNReal.ofReal (∑ a, varianceMass n m α t p i a * (endpoint n τ U a t q - τ/2)) ≤
      ENNReal.ofReal (4^8) * axisBudget n τ U t (p i,q) := by
  have he (a) : 0 ≤ endpoint n τ U a t q - τ/2 :=
    sub_nonneg.mpr (endpoint_bounds n (Ioc_subset_Icc_self hτ) hU a ht q).1
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg
    (varianceMass_nonneg n m hα ht p i a) (he a)), axisBudget, Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [ENNReal.ofReal_mul (varianceMass_nonneg n m hα ht p i a), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)^8)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (varianceMass_le_enlarged n m hα ht p i a)) _

variable [Fintype E]

theorem cone_excess_le (G : Graph V E) (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (i : V) :
    ENNReal.ofReal ((coneWeights G e U n p ht hτ hU).excessAt α i) ≤
      ENNReal.ofReal (4^8) * coneBudget n τ (shiftEnvelope U e) t (p (G.left e),p (G.right e)) := by
  have hu := shiftEnvelope_bounds hU e
  have hv : ∀ i j, Function.swap (shiftEnvelope U e) i j ∈ Icc (0:ℝ) 1 := fun i j => hu j i
  unfold ShiftWeights.excessAt coneBudget
  by_cases ha : i = G.left e
  · subst i
    rw [ite_eq_left rfl]
    exact (axis_excess_le hu hα ht hτ n p (G.left e) (p (G.right e))).trans
      (mul_le_mul_right ((le_add_right le_rfl).trans (le_add_left le_rfl)) _)
  rw [ite_eq_right ha]
  by_cases hb : i = G.right e
  · subst i
    rw [ite_eq_left rfl]
    exact (axis_excess_le hv hα ht hτ n p (G.right e) (p (G.left e))).trans
      (mul_le_mul_right ((le_add_left le_rfl).trans (le_add_left le_rfl)) _)
  rw [ite_eq_right hb, ENNReal.ofReal_zero]
  exact zero_le

/-- Absolute constant for the excess in a single bounded edge. -/
def edgeLoss : ℝ≥0∞ :=
  1 + ENNReal.ofReal (4^8) * ENNReal.ofReal (4^8) + ENNReal.ofReal (4^8)

theorem edgeHS_cone (G : Graph V E) (e f : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (J : Fin (m+2) → Fin (m+2) → ℝ) (hJ : ∀ x y, |J x y| ≤ ‖shiftInput U f (x,y)‖) :
    let W := coneWeights G e U n p ht hτ hU
    ENNReal.ofReal (W.mass * W.edgeHS α f J) ≤
      edgeLoss * coneBudget n τ (shiftEnvelope U e) t (p (G.left e),p (G.right e)) +
      ENNReal.ofReal τ * ENNReal.ofReal (varianceHS G f n α t p U) := by
  intro W
  have h := W.edgeHS_local hα ht hU f (cone_massAt_total G e U n p ht hτ hU hα _) J hJ
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ?_ (ENNReal.ofReal_mul hτ.1.le).le))
  rw [edgeLoss, add_mul, add_mul, one_mul, mul_assoc]
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
    (cone_excess_le G e U n p ht hτ hU hα _))
  · exact le_add_right le_rfl
  · rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (cone_excess_le G e U n p ht hτ hU hα _) _

/-- The constant only uses the two edge Jacobians and an absolute number. -/
def edgeBudget (G : Graph V E) (L : Forms V) (e f : E) :=
  edgeLoss * jac G L e * 4 + jac G L f

theorem edgeBudget_finite (G : Graph V E) (L : Forms V) (e f : E) :
    edgeBudget G L e f < ∞ := by
  unfold edgeBudget edgeLoss jac
  finiteness

private theorem axis_ge_one (hτ : τ ∈ Ioc (0:ℝ) 1) : 1 ≤ axisCost τ := by
  have ht := hτ.1
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2/τ)
  rw [inv_div] at h
  exact ENNReal.one_le_ofReal.mpr (by linarith [hτ.2])

section FixedScale

variable (G : Graph V E) (L : Forms V) (hL : Transverse G L) (e f : E)
    (n : ℕ) (hn : 0 < n) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hS : ∀ i x, x ∉ S i → U i x = 0)
    {τ t : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : 0 < t) (y : V → ℝ) (α : V → ℝ)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (harea : τ * areas n m S f ≤ areas n m S e)

include hL hn hS hα harea

/-- Uniform at each positive scale and every shift. The input J may vary
with the centre and need only be dominated by the original edge input. -/
theorem edgeHS_budget (J : Plane → Fin (m+2) → Fin (m+2) → ℝ)
    (hJ : ∀ z x y, |J z x y| ≤ ‖shiftInput U f (x,y)‖) :
    (∫⁻ z, let W := coneWeights G e U n (center L z + y) ht hτ hU
           ENNReal.ofReal (W.mass * W.edgeHS α f (J z))) ≤
      edgeBudget G L e f * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e) := by
  let g (z : Plane) := coneBudget n τ (shiftEnvelope U e) t
    (L (G.left e) z + y (G.left e), L (G.right e) z + y (G.right e))
  let r (z : Plane) := ENNReal.ofReal (varianceHS G f n α t (center L z + y) U)
  have hg : Measurable g :=
    (coneBudget_measurable n hτ (shiftEnvelope_bounds hU e) ht).comp
      (((L (G.left e)).continuous_of_finiteDimensional.measurable.add_const _).prodMk
       ((L (G.right e)).continuous_of_finiteDimensional.measurable.add_const _))
  have hm : Measurable (fun z => edgeLoss * g z) := measurable_const.mul hg
  have hd : (∫⁻ z, ENNReal.ofReal τ * r z) ≤
      jac G L f * (axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (varianceHS_bound G L hL f y n m hn ht α hα S U hU hS) _).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul hτ.1.le]
    refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal harea).trans ?_) _
    exact le_mul_of_one_le_left' (one_le_pow₀ (axis_ge_one hτ))
  calc
    _ ≤ ∫⁻ z, edgeLoss * g z + ENNReal.ofReal τ * r z :=
      lintegral_mono fun z => edgeHS_cone G e f U n (center L z + y) ht hτ hU hα (J z) (hJ z)
    _ ≤ _ := by
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by unfold edgeLoss; finiteness)]
      refine (add_le_add (mul_le_mul_right (shiftBudget_bound G L hL e n hn S U hU hS hτ ht y) _)
        hd).trans_eq ?_
      unfold edgeBudget
      ring

/-- The assertion for the real kernels in the block test, including the exact S/K
normalization on the least-area edge. -/
theorem boundedHS_budget {K : ℝ} (hK : 4/τ^2 ≤ K) :
    (∫⁻ z, let W := coneWeights G e U n (center L z + y) ht hτ hU
           ENNReal.ofReal (W.mass * W.edgeHS α f (W.boundedAt K f))) ≤
      edgeBudget G L e f * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e) :=
  edgeHS_budget G L hL e f n hn S U hU hS hτ ht y α hα harea _
    (fun z => (coneWeights G e U n (center L z + y) ht hτ hU).boundedAt_le hK f)

end FixedScale

end Entangled.ContinuousGrid
