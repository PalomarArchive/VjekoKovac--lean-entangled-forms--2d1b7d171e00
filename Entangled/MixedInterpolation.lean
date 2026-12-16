module

public import Entangled.MixedRareHessian

/-!
# Resolvent interpolation on rectangular matrices

We use the algebraic cancellation from the interpolation calculation in
Entangled.Matrix. The estimates below work directly with the square of
the Hilbert–Schmidt norm so no matrix norm instance has to be chosen.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Entangled.Resolvent

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {m : ℕ} {l b L k : ℝ} {S : Matrix I J ℝ}

theorem hs_energy_mul (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    energy (A * B) ≤ energy A * energy B := by
  conv_rhs => rhs; rw [← energy_transpose B]
  unfold energy
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [Matrix.mul_apply]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem hs_energy_sub (A B : Matrix I J ℝ) :
    energy (A - B) ≤ 2 * energy A + 2 * energy B := by
  simp only [energy, Matrix.sub_apply, Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith only [sq_nonneg (A i j + B i j)]

theorem hs_energy_smul (t : ℝ) (A : Matrix I J ℝ) :
    energy (t • A) = t ^ 2 * energy A := by
  simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem weighted_energy (hm : 0 < m) (hL : 0 < L) (V : ℕ → Matrix I J ℝ) :
    energy (∑ j ∈ range (m + 1), weight m L j • V j) ≤
      Real.cosh (Real.sqrt 2) * ∑ j ∈ range (m + 1), |weight m L j| * energy (V j) := by
  simp only [energy, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := range (m + 1))]
  apply sum_le_sum
  intro k _
  erw [Matrix.sum_apply]
  have hx := weighted_norm_sq hm hL (fun j => V j i k)
  simpa only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Finset.mul_sum] using hx

theorem gram_contraction (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hl : 0 < l) (hlb : l * b ≤ 1 / 4) (C : Matrix I K ℝ) :
    energy ((l • (S * Sᵀ)) * C) ≤ (1 / 4 : ℝ) ^ 2 * energy C := by
  rw [Matrix.smul_mul, hs_energy_smul, Matrix.mul_assoc]
  apply (mul_le_mul_of_nonneg_left
    ((hs.mul _).trans (mul_le_mul_of_nonneg_left (ht.mul C) hb)) (sq_nonneg l)).trans
  rw [← mul_assoc b, ← sq, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hl.le hb) hlb 2) (energy_nonneg _)

variable [DecidableEq I]

theorem gram_power (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hl : 0 < l) (hlb : l * b ≤ 1 / 4) (C : Matrix I K ℝ) (n : ℕ) :
    energy ((l • (S * Sᵀ)) ^ n * C) ≤ ((1 / 4 : ℝ) ^ n) ^ 2 * energy C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ' (1 / 4 : ℝ), mul_pow, mul_assoc]
    exact (gram_contraction hb hs ht hl hlb _).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

def tailNode (m : ℕ) (L : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ) (j : ℕ) :=
  let t := node m L j
  t • ((t • (S * Sᵀ)) ^ m * (res t S * C))

theorem node_energy (hm : 0 < m) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hlb : L * b ≤ 1 / 4) (C : Matrix I K ℝ) (j : ℕ) :
    energy (tailNode m L S C j) ≤ ((1 / 4 : ℝ) ^ m) ^ 2 * (4 * energy C) := by
  have hp := node_pos hm hL j
  have hu := (node_bounds hm hL j).2
  have hx := (mul_le_mul_of_nonneg_right hu hb).trans hlb
  have hh : node m L j ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le (hu.trans hL') 2
  unfold tailNode
  rw [hs_energy_smul]
  apply (mul_le_of_le_one_left (energy_nonneg _) hh).trans
  exact (gram_power hb hs ht hp hx _ m).trans
    (mul_le_mul_of_nonneg_left (res_energy (small_of_op ht hp.le hx) C) (sq_nonneg _))

def gramTail (m : ℕ) (L : ℝ) (S : Matrix I J ℝ) :=
  tailOp m L (S * Sᵀ) (fun j => res (node m L j) S)

theorem tail_energy (hm : 0 < m) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hs : opSq S b) (ht : opSq Sᵀ b)
    (hlb : L * b ≤ 1 / 4) (C : Matrix I K ℝ) :
    energy (gramTail m L S * C) ≤ Real.cosh (Real.sqrt 2) ^ 2 *
      (((1 / 4 : ℝ) ^ m) ^ 2 * (4 * energy C)) := by
  have he : gramTail m L S * C = ∑ j ∈ range (m + 1), weight m L j • tailNode m L S C j := by
    simp only [gramTail, tailOp, Matrix.sum_mul, Matrix.smul_mul, tailNode, smul_smul,
      Matrix.mul_assoc]
  rw [he]
  apply (weighted_energy hm hL _).trans
  rw [sq (Real.cosh _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.cosh_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight_total_le hm hL)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (energy_nonneg C))))
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (node_energy hm hL hL' hb hs ht hlb C j) (abs_nonneg _)

end Entangled.Spectral
