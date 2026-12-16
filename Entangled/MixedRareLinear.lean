module

public import Entangled.MixedRareHigher

/-!
# Linear terms paired with an exceptional increment

We pair each summand of V separately with the symmetric matrix A. This
avoids any identification of differently indexed column tensor spaces.
Only the equality of their Gram matrices enters the calculation.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {η M δ : ℝ} {r : I → ℝ} {A : Matrix I I ℝ}

theorem hsDot_young (hm : 0 ≤ M) (he : 0 < η) (T Y : Matrix I K ℝ) :
    M * (2 * |hsDot T Y|) ≤ η * energy Y + M ^ 2 / η * energy T := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hsDot_cs T Y) (by norm_num : (0 : ℝ) ≤ 2)) hm).trans
  rw [← hsNorm_sq Y, ← hsNorm_sq T]
  field_simp
  nlinarith only [sq_nonneg (M * hsNorm T - η * hsNorm Y)]

theorem hsDot_young_error (hm : 0 ≤ M) (hd : 0 < δ) (Z A : Matrix I I ℝ) :
    M * (Real.sqrt δ * |hsDot Z A|) ≤ δ * energy A + M ^ 2 * energy Z := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hsDot_cs Z A) (Real.sqrt_nonneg _)) hm).trans
  rw [← hsNorm_sq A, ← hsNorm_sq Z]
  have h := sq_nonneg (M * hsNorm Z - Real.sqrt δ * hsNorm A)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hd.le] at h
  linarith only [h, mul_nonneg hd.le (sq_nonneg (hsNorm A)),
    mul_nonneg (sq_nonneg M) (sq_nonneg (hsNorm Z))]

theorem hsDot_transpose (ha : Aᵀ = A) (U : Matrix I I ℝ) :
    hsDot Uᵀ A = hsDot U A := by
  rw [hsDot, transpose_transpose, hsDot, ← trace_transpose (Uᵀ * A), transpose_mul,
    transpose_transpose, ha, trace_mul_comm]

theorem energy_gram_eq (A : Matrix I I ℝ) {U : Matrix I K ℝ} {C : Matrix I L ℝ}
    (hu : U * Uᵀ = C * Cᵀ) : energy (A * U) = energy (A * C) := by
  rw [energy_trace, energy_trace, transpose_mul, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, hu, Matrix.mul_assoc, Matrix.mul_assoc]

theorem rare_factor_pair (ha : Aᵀ = A) (hm : 0 ≤ M) (hd : 0 < δ)
    (he : 0 < η) (he' : η ≤ 1) (T D : Matrix I K ℝ) (Z : Matrix I I ℝ) :
    M * |hsDot (T * Dᵀ + (T * Dᵀ)ᵀ + Real.sqrt δ • Z) A| ≤
      η * energy (A * D) + M ^ 2 / η * (energy T + energy Z) + δ * energy A := by
  rw [hsDot_add, hsDot_add, hsDot_transpose ha, hsDot_smul, hsDot_right, transpose_transpose,
    ← two_mul]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_add]
  have h : M ^ 2 ≤ M ^ 2 / η := by
    rw [le_div_iff₀ he]
    exact mul_le_of_le_one_right (sq_nonneg _) he'
  linarith only [hsDot_young hm he T (A * D), hsDot_young_error hm hd Z A,
    mul_le_mul_of_nonneg_right h (energy_nonneg Z)]

theorem rare_factor_tensor [DecidableEq I] (ha : Aᵀ = A) (hm : 0 ≤ M) (hd : 0 < δ)
    (he : 0 < η) (he' : η ≤ 1) (F : Matrix I J ℝ) {D : Matrix I K ℝ}
    (hu : ∀ i, rowSq D i ≤ 1) {V : Matrix I I ℝ} (hv : Vᵀ = V) :
    M * |hsDot (V ⊙ (D * Dᵀ)) A| ≤ η * energy (A * rowTensor F D) +
      M ^ 2 / η * (4 * gramHessian δ F V) + δ * energy A := by
  obtain ⟨T,Z,hf,hb⟩ := gram_factorization hd F V hv
  have hh : V ⊙ (D * Dᵀ) =
      rowTensor T D * (rowTensor F D)ᵀ + (rowTensor T D * (rowTensor F D)ᵀ)ᵀ +
      Real.sqrt δ • (Z ⊙ (D * Dᵀ)) := by
    rw [hf, transpose_mul, transpose_transpose, ← rowTensor_gram, ← rowTensor_gram]
    ext i j
    simp only [hadamard_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hh]
  apply (rare_factor_pair ha hm hd he he' _ _ _).trans
  have ht := rowTensor_energy T (H := D) (C := 1) hu
  have hz := hadamard_energy Z (H := D) zero_le_one hu
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (by linarith only [ht,hz,hb]) (by positivity)) _) _

variable [DecidableEq I] [DecidableEq J] [DecidableEq E] {F : E → Matrix I J ℝ} {s : Finset E}

theorem rare_single (hr : ∀ i, 0 < r i) (ha : Aᵀ = A) (hm : 0 ≤ M) (hd : 0 < δ)
    (he : 0 < η) (he' : η ≤ 1) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {e : E} (h : e ∈ s) (d : E → J → ℝ) :
    M * |hsDot (word r F s (chooseDir d {e})) A| ≤ η * energy (A * block r F s) +
      M ^ 2 / η * (4 * gramHessian δ (F e) (corr (F e) (d e))) + δ * energy A := by
  have hu := grouped_unit hr (s.erase e) (fun a h => hf a (mem_erase.mp h).2)
  have hh := rare_factor_tensor ha hm hd he he' (F e) hu (corr_symm (F e) (d e))
  rw [word_one hr F h, ← energy_gram_eq A (one_gram hr F h)]
  exact hh

theorem rare_single_sum (hr : ∀ i, 0 < r i) (ha : Aᵀ = A) (hm : 0 ≤ M) (hd : 0 < δ)
    (he : 0 < η) (he' : η ≤ 1) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (d : E → J → ℝ) :
    M * (∑ e ∈ s, |hsDot (word r F s (chooseDir d {e})) A|) ≤
      s.card * (η * energy (A * block r F s)) +
      M ^ 2 / η * (4 * edgeCost δ F s d) + s.card * (δ * energy A) := by
  rw [Finset.mul_sum]
  apply (sum_le_sum (s := s) (fun e h => rare_single hr ha hm hd he he' hf h d)).trans
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, edgeCost]
  exact le_rfl

end Entangled.Spectral
