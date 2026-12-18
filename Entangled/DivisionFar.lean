module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Division by a coordinate away from the zero hyperplane

At a point x with |xᵢ| ≥ 1, use y ↦ yᵢ/xᵢ to take that coordinate
to one. This map has norm at most one. A fixed smooth extension of the
reciprocal near one now suffices for arbitrary derivative orders.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open Filter
open scoped SchwartzMap Topology ContDiff

private theorem smooth_reciprocal :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ᶠ t in 𝓝 (1 : ℝ), ψ t * t = 1 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let d (t : ℝ) := t ^ 2 + (1 - b t) ^ 2
  have hd (t : ℝ) : d t ≠ 0 := by
    unfold d
    rcases eq_or_ne t 0 with rfl|ht
    · have h : b 0 = 0 := b.zero_of_le_dist (by norm_num [b, Real.dist_eq])
      norm_num [h]
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)).ne'
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hs : ContDiff ℝ ∞ d := by unfold d; fun_prop
  refine ⟨fun t => (d t)⁻¹ * t, (hs.inv hd).mul contDiff_id, ?_⟩
  filter_upwards [b.eventuallyEq_one] with t ht
  change b t = 1 at ht
  have he : d t = t * t := by simp [d, ht, pow_two]
  rw [mul_assoc, ← he, inv_mul_cancel₀ (hd t)]

theorem division_far {V : Type} [Fintype V] (i : V) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (g : (V → ℝ) → ℂ),
      (∀ x, x i • g x = f x) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ n, SchwartzMap.seminorm ℝ k j f ≤ B) →
      ∀ x : V → ℝ, 1 ≤ |x i| → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C * B := by
  obtain ⟨ψ,hψ,hrec⟩ := smooth_reciprocal
  refine ⟨∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j ψ 1‖,
    Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro f g hfg B hB hf x hx
  let r := (x i)⁻¹
  let L : (V → ℝ) →L[ℝ] ℝ := r • ContinuousLinearMap.proj i
  have hr : ‖r‖ ≤ 1 := by
    rw [Real.norm_eq_abs, show r = (x i)⁻¹ from rfl, abs_inv]
    exact inv_le_one_of_one_le₀ hx
  have hl : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun y => ?_
    change ‖r • y i‖ ≤ _
    rw [norm_smul, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (norm_le_pi_norm y i)
  have he : L x = 1 := inv_mul_cancel₀ (abs_pos.mp (lt_of_lt_of_le zero_lt_one hx))
  have hlψ : ContDiff ℝ n (ψ ∘ L) := (hψ.of_le (by exact_mod_cast le_top)).comp L.contDiff
  have heq : g =ᶠ[𝓝 x] fun y => r • ((ψ ∘ L) y • f y) := by
    have ht : Tendsto L (𝓝 x) (𝓝 1) := he ▸ L.continuous.tendsto x
    filter_upwards [ht.eventually hrec] with y hy
    rw [Function.comp_apply, ← hfg y, ← smul_assoc, smul_eq_mul, ← smul_assoc, smul_eq_mul,
      mul_assoc, mul_left_comm, show r * y i = L y from rfl, hy, one_smul]
  have hnorm (j : ℕ) : ‖iteratedFDeriv ℝ j (ψ ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j ψ 1‖ := by
    rw [L.iteratedFDeriv_comp_right hψ x (by exact_mod_cast le_top), he]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simpa using pow_le_one₀ (n := j) (norm_nonneg _) hl
  have hprod : ContDiff ℝ n (fun y => (ψ ∘ L) y • f y) := hlψ.smul (f.smooth n)
  rw [(heq.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_const_smul_apply' hprod.contDiffAt,
    norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hr)
    (pow_nonneg (norm_nonneg x) k)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_smul_le hlψ (f.smooth n) x le_rfl) (pow_nonneg (norm_nonneg x) k)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hnorm j) (by positivity))
    ((SchwartzMap.le_seminorm ℝ k (n-j) f x).trans (hf _ (Nat.sub_le n j)))
    (by positivity) (by positivity)

end Entangled.Transfer
