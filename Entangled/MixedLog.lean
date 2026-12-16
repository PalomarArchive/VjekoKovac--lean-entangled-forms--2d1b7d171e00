module

public import Entangled.Matrix

/-!
# Logarithm estimates for simultaneous column changes

Write A for the concatenated matrix, Y = AAᵀ and R = log(I + Y/δ).
These bounds keep the row masses explicit. In particular the row of RA
is controlled by the original row of A, even when some cell masses vanish.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral

open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def rowSq (A : Matrix I J ℝ) (i : I) := ∑ j, A i j ^ 2

omit [Fintype I] in
theorem rowSq_nonneg (A : Matrix I J ℝ) (i : I) : 0 ≤ rowSq A i := by
  unfold rowSq
  positivity

omit [Fintype I] in
theorem rowSq_eq (A : Matrix I J ℝ) (i : I) : rowSq A i = (A * Aᵀ) i i := by
  simp only [rowSq, Matrix.mul_apply, transpose_apply, sq]

/-- Fixed spectral scale used in the estimates. -/
def logSize (δ : ℝ) (A : Matrix I J ℝ) := 1 + Real.log (1 + energy A / δ)

theorem one_le_logSize {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ) : 1 ≤ logSize δ A :=
  le_add_of_nonneg_right (Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (energy_nonneg A) hd.le)))

theorem log_sq_le_four {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ^ 2 ≤ 4 * u := by
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (1 + u))
  rw [Real.log_sqrt (by positivity)] at hh
  have hl := Real.log_nonneg (le_add_of_nonneg_right hu)
  have he : Real.sqrt (1 + u) ≤ 1 + Real.sqrt u := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]⟩
  apply (pow_le_pow_left₀ hl (show Real.log (1 + u) ≤ 2 * Real.sqrt u by linarith) 2).trans
  rw [mul_pow, Real.sq_sqrt hu]
  norm_num

variable [DecidableEq I]

def spectralLog (δ : ℝ) (A : Matrix I J ℝ) (i : I) :=
  Real.log (1 + spectrumOf A i / δ)

def logMatrix (δ : ℝ) (A : Matrix I J ℝ) : Matrix I I ℝ :=
  (rotate A)ᵀ * diagonal (spectralLog δ A) * rotate A

theorem spectralLog_nonneg {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ) (i : I) :
    0 ≤ spectralLog δ A i :=
  Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (spectrum_nonneg A i) hd.le))

theorem spectralLog_le {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ) (i : I) :
    spectralLog δ A i ≤ logSize δ A := by
  have hi := div_nonneg (spectrum_nonneg A i) hd.le
  unfold spectralLog logSize
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact Real.log_le_log (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_right (spectrum_bound A i) hd.le) _)

theorem logMatrix_symm (δ : ℝ) (A : Matrix I J ℝ) :
    (logMatrix δ A)ᵀ = logMatrix δ A := by
  rw [logMatrix, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
    Matrix.mul_assoc]

theorem logMatrix_entry (δ : ℝ) (A : Matrix I J ℝ) (i j : I) :
    logMatrix δ A i j = ∑ k, rotate A k i * spectralLog δ A k * rotate A k j := by
  rw [logMatrix, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

theorem logPair_sum (δ : ℝ) (A : Matrix I J ℝ) (V : Matrix I I ℝ) :
    logPair δ A V = ∑ i, ∑ j, logMatrix δ A i j * V i j := by
  simp only [logPair, Matrix.mul_apply, transpose_apply, logMatrix_entry,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext k; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold spectralLog
  ring

/-- Pointwise identity for the diagonal of Y, used three times below. -/
theorem row_expansion (A : Matrix I J ℝ) (i : I) :
    rowSq A i = ∑ k, (rotate A k i) ^ 2 * spectrumOf A k := by
  have he : A * Aᵀ = (rotate A)ᵀ * diagonal (spectrumOf A) * rotate A := by
    rw [← diag_gram, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rotate_left,
      Matrix.one_mul, Matrix.mul_assoc, rotate_left, Matrix.mul_one]
  rw [rowSq_eq, he, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  rw [mul_diagonal, transpose_apply]
  ring

theorem logMatrix_op (A : Matrix I J ℝ) {δ : ℝ} (hd : 0 < δ) (N : Matrix I K ℝ) :
    energy (logMatrix δ A * N) ≤ logSize δ A ^ 2 * energy N := by
  have ho : (rotate A)ᵀᵀ * (rotate A)ᵀ = 1 := by rw [transpose_transpose, rotate_right]
  rw [logMatrix, Matrix.mul_assoc, Matrix.mul_assoc, energy_left _ ho]
  conv_rhs => rhs; rw [← energy_left _ (rotate_left A) N]
  simp only [energy, diagonal_mul, mul_pow, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spectralLog_nonneg hd A i)
    (spectralLog_le hd A i) 2) (sq_nonneg _)

/-- The log matrix, restricted to the unchanged part of a block. -/
theorem logMatrix_block {A : Matrix I J ℝ} {M : Matrix I K ℝ}
    (hM : dominated M A) {δ : ℝ} (hd : 0 < δ) (i : I) :
    rowSq (logMatrix δ A * M) i ≤ logSize δ A ^ 2 * rowSq A i := by
  let z k := rotate A k i * spectralLog δ A k
  have h : rowSq (logMatrix δ A * M) i = ∑ l, (∑ k, z k * (rotate A * M) k l) ^ 2 := by
    unfold rowSq
    rw [logMatrix, Matrix.mul_assoc]
    apply sum_congr rfl
    intro k _
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, z]
  rw [h, row_expansion, Finset.mul_sum]
  apply (dominated_rotate hM z).trans
  apply sum_le_sum
  intro k _
  unfold z
  rw [mul_pow, mul_comm (spectrumOf A k), mul_right_comm,
    mul_comm ((rotate A k i) ^ 2 * _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (spectralLog_nonneg hd A k) (spectralLog_le hd A k) 2)
    (mul_nonneg (sq_nonneg _) (spectrum_nonneg A k))

/-- Row square bound for the matrix logarithm. -/
theorem logMatrix_row (A : Matrix I J ℝ) {δ : ℝ} (hd : 0 < δ) (i : I) :
    δ * rowSq (logMatrix δ A) i ≤ 4 * rowSq A i := by
  have he : logMatrix δ A * (logMatrix δ A)ᵀ =
      ((rotate A)ᵀ * diagonal (fun k => spectralLog δ A k ^ 2)) * rotate A := by
    rw [logMatrix_symm, logMatrix]
    let O := rotate A
    let D := diagonal (spectralLog δ A)
    have h : D * D = diagonal (fun k => spectralLog δ A k ^ 2) := by
      simp only [D, diagonal_mul_diagonal, sq]
    rw [← h]
    change Oᵀ * D * O * (Oᵀ * D * O) = Oᵀ * (D * D) * O
    have hl : O * Oᵀ = 1 := rotate_right A
    rw [← Matrix.mul_assoc _ _ O, ← Matrix.mul_assoc _ _ D,
      Matrix.mul_assoc (Oᵀ * D) O Oᵀ, hl, Matrix.mul_one, Matrix.mul_assoc Oᵀ D D]
  rw [rowSq_eq, he, Matrix.mul_apply, row_expansion, Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_diagonal, transpose_apply]
  have h := log_sq_le_four (div_nonneg (spectrum_nonneg A k) hd.le)
  rw [← mul_div_assoc, le_div_iff₀ hd] at h
  unfold spectralLog
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (rotate A k i))]

theorem logMatrix_diag (A : Matrix I J ℝ) {δ : ℝ} (hd : 0 < δ) (i : I) :
    δ * logMatrix δ A i i ≤ rowSq A i := by
  rw [logMatrix_entry, row_expansion, Finset.mul_sum]
  apply sum_le_sum
  intro k _
  have hh := div_nonneg (spectrum_nonneg A k) hd.le
  have hh' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + spectrumOf A k / δ)
  rw [add_sub_cancel_left, le_div_iff₀ hd] at hh'
  unfold spectralLog
  nlinarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg (rotate A k i))]

theorem logMatrix_point (A : Matrix I J ℝ) {δ : ℝ} (hd : 0 < δ)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, rowSq A i ≤ r i ^ 2) (i j : I) :
    δ * |logMatrix δ A i j| ≤ r i * r j := by
  have h (u : I) (k : I) : 0 ≤ δ * (rotate A k u * spectralLog δ A k * rotate A k u) := by
    rw [mul_right_comm, ← sq]
    exact mul_nonneg hd.le (mul_nonneg (sq_nonneg _) (spectralLog_nonneg hd A k))
  have hsum (u : I) : δ * logMatrix δ A u u ≤ r u ^ 2 :=
    (logMatrix_diag A hd u).trans (ha u)
  have hp (u : I) : 0 ≤ δ * logMatrix δ A u u := by
    rw [logMatrix_entry, Finset.mul_sum]
    exact sum_nonneg fun k _ => h u k
  apply (sq_le_sq₀ (mul_nonneg hd.le (abs_nonneg _)) (mul_nonneg (hr i) (hr j))).mp
  rw [mul_pow, sq_abs, ← mul_pow, mul_pow (r i)]
  apply le_trans _ (mul_le_mul (hsum i) (hsum j) (hp j) (sq_nonneg _))
  simp only [logMatrix_entry, Finset.mul_sum _ _ δ]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => h i k) (fun k _ => h j k)
  intro k _
  exact le_of_eq (by ring)
end Entangled.Spectral
