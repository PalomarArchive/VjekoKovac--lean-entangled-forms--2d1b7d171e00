module

public import Entangled.PlaneRowRecovery
public import Entangled.WindowTriangle

/-!
# Size of the interpolation parameters at the least-area edge

For K = 4/τ² the degree is bounded by 6H and each interpolation
node has reciprocal at most 108 H² / L. Here L is the upper
resolvent parameter, independent of K, and H = log(2/τ).
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Real Entangled.Resolvent

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V}
  {P : Set V} {n m : ℕ} (D : WindowData G P L n m)

theorem K_ge_two : 2 ≤ D.K := by
  obtain ⟨hl,hu⟩ := D.cutoff
  unfold K
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem log_K : log D.K = 2 * D.H := by
  have ht := D.cutoff.1
  have he : D.K = (2/D.τ)^2 := by unfold K; ring
  rw [he, log_pow, H]
  norm_num

theorem interpolation_steps (hh : 1 ≤ D.H) : (steps D.K : ℝ) ≤ 6 * D.H := by
  have hp := D.K_ge_two
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have hl := logb_pos (by norm_num : (1:ℝ) < 2) (by linarith : 1 < 2 * D.K)
  refine (Nat.ceil_lt_add_one hl.le).le.trans ?_
  rw [logb, log_mul (by norm_num) (by linarith : D.K ≠ 0), D.log_K,
    ← le_sub_iff_add_le, div_le_iff₀ (by linarith : (0:ℝ) < log 2)]
  nlinarith

theorem interpolation_rate (hh : 1 ≤ D.H) {l : ℝ} (hl : 0 < l) (j : ℕ) :
    (node (steps D.K) l j)⁻¹ ≤ 108 * D.H^2 / l := by
  have hm := (steps_bounds D.K_ge_two).1
  have hb := (node_bounds hm hl j).1
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by positivity) hb).trans ?_
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) (D.interpolation_steps hh) 2
  field_simp
  linarith only [hs]

def tailDelta := ((2 * D.K)^4)⁻¹

theorem tailDelta_bounds : 0 < D.tailDelta ∧ D.tailDelta ≤ 1/2 := by
  have hk := D.K_ge_two
  have h : 2 ≤ (2 * D.K)^4 := by
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) (show (2:ℝ) ≤ 2 * D.K by linarith) 4
    norm_num at this
    linarith
  unfold tailDelta
  rw [← one_div]
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_two h⟩

theorem tailDelta_log (hh : 1 ≤ D.H) : log (2 / D.tailDelta) ≤ 13 * D.H := by
  have hk := D.K_ge_two
  unfold tailDelta
  rw [div_inv_eq_mul, log_mul (by norm_num) (by positivity), log_pow,
    log_mul (by norm_num) (by positivity), D.log_K]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Entangled.ContinuousGrid.WindowData
