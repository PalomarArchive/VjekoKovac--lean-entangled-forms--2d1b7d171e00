module

public import Entangled.MixedInterpolation

/-!
# Removing the exceptional resolvent

This is the row recovery inequality of §4 with explicit constants. The
tail is factored through SᵀDS before estimating its Hilbert–Schmidt
norm. The interpolation order is the ceiling of log₂(2k).
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Entangled.Resolvent

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
  {m : ℕ} {l b L k δ : ℝ} {S : Matrix I J ℝ}

theorem steps_rate (hk : 2 ≤ k) :
    k ^ 2 * (1 / 4 : ℝ) ^ steps k ≤ 1 / 4 := by
  have hh := (steps_bounds hk).2
  have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * k by linarith) hh 2
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h2
  norm_num at h2
  rw [one_div, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem scaled_tail_energy (hk : 2 ≤ k) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hlb : L * b ≤ 1 / 4) (C : Matrix I K ℝ) :
    k ^ 4 * energy (gramTail (steps k) L S * C) ≤
      Real.cosh (Real.sqrt 2) ^ 2 / 4 * energy C := by
  apply (mul_le_mul_of_nonneg_left
    (tail_energy (steps_bounds hk).1 hL hL' hb hs ht hlb C) (by positivity : 0 ≤ k ^ 4)).trans
  have h1 := pow_le_pow_left₀ (by positivity) (steps_rate hk) 2
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (sq_nonneg (Real.cosh (Real.sqrt 2))) (energy_nonneg C))
  linarith only [h2]

omit [Fintype K] in
theorem gram_cancellation (hm : 0 < m) (hL : 0 < L)
    (hb : 0 ≤ b) (ht : opSq Sᵀ b) (hlb : L * b ≤ 1 / 4)
    (D : Matrix I I ℝ) (C : Matrix I K ℝ) :
    Sᵀ * D * C = (∑ j ∈ range (m + 1), weight m L j •
      (Sᵀ * D * (res (node m L j) S * C))) -
      (Sᵀ * D * S) * (Sᵀ * (gramTail m L S * C)) := by
  have hr (j : ℕ) (_hj : j ∈ range (m + 1)) :
      (1 - node m L j • (S * Sᵀ)) * res (node m L j) S = 1 := by
    have hu := (node_bounds hm hL j).2
    exact res_left (small_of_op ht (node_pos hm hL j).le
      ((mul_le_mul_of_nonneg_right hu hb).trans hlb))
  have hh := cancellation hm hL (S * Sᵀ) (fun j => res (node m L j) S) hr
  have ha := congrArg (fun A : Matrix I I ℝ => Sᵀ * D * (A * C)) hh
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_assoc] at ha
  simp only [gramTail, Matrix.mul_assoc]
  exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp ha).symm

variable [DecidableEq J]

theorem scaled_edge (hd : 0 < δ) (hk : 0 < k) (S : Matrix I J ℝ) (d : I → ℝ) :
    energy (Sᵀ * diagonal d * S) ≤ 4 * (δ + 2 * energy (k⁻¹ • Sᵀ : Matrix J I ℝ)) *
      exceptionalCost δ k Sᵀ d * k ^ 4 := by
  have hh := exceptional_bound hd hk Sᵀ d
  rw [corr, transpose_transpose, exceptionalConst] at hh
  apply le_of_mul_le_mul_left _ hd
  apply hh.trans
  exact le_of_eq (by ring)

/-- Contribution of the interpolation tail. Its coefficient has no
power of k other than the normalization of the original edge. -/
theorem recovery_error (hk : 2 ≤ k) (hd : 0 < δ) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hlb : L * b ≤ 1 / 4) (d : I → ℝ) (C : Matrix I K ℝ) :
    energy ((Sᵀ * diagonal d * S) * (Sᵀ * (gramTail (steps k) L S * C))) ≤
      (δ + 2 * energy (k⁻¹ • Sᵀ : Matrix J I ℝ)) *
        exceptionalCost δ k Sᵀ d * b * Real.cosh (Real.sqrt 2) ^ 2 * energy C := by
  let B := (δ + 2 * energy (k⁻¹ • Sᵀ : Matrix J I ℝ)) * exceptionalCost δ k Sᵀ d
  have h0 : 0 ≤ B := mul_nonneg
    (add_nonneg hd.le (mul_nonneg (by norm_num) (energy_nonneg _))) (gramHessian_nonneg hd _ _)
  apply (hs_energy_mul _ _).trans
  apply (mul_le_mul (scaled_edge hd (show 0 < k by linarith) S d) (ht.mul _)
    (energy_nonneg _) ((energy_nonneg _).trans
      (scaled_edge hd (show 0 < k by linarith) S d))).trans
  have hh := mul_le_mul_of_nonneg_left (scaled_tail_energy hk hL hL' hb hs ht hlb C)
    (mul_nonneg h0 hb)
  unfold B at hh
  linarith only [hh]

/-- Row recovery for an arbitrary real diagonal direction d. The
exceptional cost is precisely the row Hessian for S/k. -/
theorem recover_row_energy (hk : 2 ≤ k) (hd : 0 < δ) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hlb : L * b ≤ 1 / 4) (d : I → ℝ) (C : Matrix I K ℝ) :
    energy (Sᵀ * diagonal d * C) ≤ 2 * Real.cosh (Real.sqrt 2) *
      (∑ j ∈ range (steps k + 1), |weight (steps k) L j| *
        energy (Sᵀ * diagonal d * (res (node (steps k) L j) S * C))) +
      2 * (δ + 2 * energy (k⁻¹ • Sᵀ : Matrix J I ℝ)) * exceptionalCost δ k Sᵀ d *
        b * Real.cosh (Real.sqrt 2) ^ 2 * energy C := by
  have hm := (steps_bounds hk).1
  rw [gram_cancellation hm hL hb ht hlb (diagonal d) C]
  apply (hs_energy_sub _ _).trans
  have h1 := weighted_energy hm hL (fun j => Sᵀ * diagonal d * (res (node (steps k) L j) S * C))
  have h2 := recovery_error hk hd hL hL' hb hs ht hlb d C
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))).trans
  exact le_of_eq (by ring)

theorem exceptional_row_cost (δ k : ℝ) (S : Matrix I J ℝ) (d : I → ℝ) :
    exceptionalCost δ k Sᵀ d = rowHessian δ (k⁻¹ • S) (diagonal d) := by
  rw [exceptionalCost, corr, rowHessian, transpose_smul, transpose_smul, transpose_transpose]

/-- Row gain after removing the resolvent and using the two-sided
change of row measure. None of the row densities must be positive
on its entire support. -/
theorem recover_midpoint (hk : 2 ≤ k) (hd : 0 < δ) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hlb : L * b ≤ 1 / 4) {d : I → ℝ} (hu : ∀ i, |d i| ≤ 1)
    (hp : opSq (weightedRows S d)ᵀ b) (hn : opSq (weightedRows S (-d))ᵀ b) (C : Matrix I K ℝ) :
    energy (Sᵀ * diagonal d * C) ≤ 2 * Real.cosh (Real.sqrt 2) *
      (∑ j ∈ range (steps k + 1), |weight (steps k) L j| *
        ((rarePotential (node (steps k) L j) (weightedRows S d) (weightedRows C d) +
          rarePotential (node (steps k) L j) (weightedRows S (-d)) (weightedRows C (-d))) / 2 -
          rarePotential (node (steps k) L j) S C)) +
      2 * (δ + 2 * energy (k⁻¹ • Sᵀ : Matrix J I ℝ)) *
        rowHessian δ (k⁻¹ • S) (diagonal d) * b * Real.cosh (Real.sqrt 2) ^ 2 * energy C := by
  apply (recover_row_energy hk hd hL hL' hb hs ht hlb d C).trans
  rw [exceptional_row_cost]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
  apply sum_le_sum
  intro j _
  have hm := (steps_bounds hk).1
  have hl := (node_pos hm hL j).le
  have hx := (mul_le_mul_of_nonneg_right (node_bounds hm hL j).2 hb).trans hlb
  exact mul_le_mul_of_nonneg_left
    (rare_midpoint hl hx (small_of_op ht hl hx) C hu hp hn) (abs_nonneg _)

end Entangled.Spectral
