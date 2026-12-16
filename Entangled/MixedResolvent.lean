module

public import Entangled.MixedExpectation

/-!
# Resolvents of real Gram matrices in the distinguished-edge argument

All norms in these estimates are norms in orthonormal cell coordinates.
We construct the inverse by diagonalization. The smallness condition
is a result of a weighted Schur test on the original rectangular matrix.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Real Hilbert–Schmidt pairing. -/
def hsDot (A B : Matrix I J ℝ) : ℝ := (Aᵀ * B).trace

theorem hsDot_sum (A B : Matrix I J ℝ) :
    hsDot A B = ∑ i, ∑ j, A i j * B i j := by
  rw [hsDot, trace]
  simp only [diag_apply, Matrix.mul_apply, transpose_apply]
  rw [sum_comm]

theorem hsDot_self (A : Matrix I J ℝ) : hsDot A A = energy A := by
  rw [hsDot, energy_trace, trace_mul_comm]

theorem hsDot_comm (A B : Matrix I J ℝ) : hsDot A B = hsDot B A := by
  rw [hsDot_sum, hsDot_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem hsDot_cs (A B : Matrix I J ℝ) : |hsDot A B| ≤ hsNorm A * hsNorm B := by
  rw [hsDot_sum]; exact hs_CS A B

theorem hsDot_left (A : Matrix I J ℝ) (B : Matrix J K ℝ) (C : Matrix I K ℝ) :
    hsDot (A * B) C = hsDot B (Aᵀ * C) := by
  rw [hsDot, hsDot, transpose_mul, Matrix.mul_assoc]

theorem hsDot_right (A : Matrix I J ℝ) (B : Matrix J K ℝ) (C : Matrix I K ℝ) :
    hsDot (A * B) C = hsDot A (C * Bᵀ) := by
  rw [hsDot, hsDot, transpose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem hsDot_sub (A B C : Matrix I J ℝ) : hsDot (A - B) C = hsDot A C - hsDot B C := by
  simp only [hsDot, transpose_sub, Matrix.sub_mul, trace_sub]

theorem hsDot_add (A B C : Matrix I J ℝ) : hsDot (A + B) C = hsDot A C + hsDot B C := by
  simp only [hsDot, transpose_add, Matrix.add_mul, trace_add]

theorem hsDot_smul (t : ℝ) (A B : Matrix I J ℝ) : hsDot (t • A) B = t * hsDot A B := by
  simp only [hsDot, transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem hsDot_sub' (A B C : Matrix I J ℝ) : hsDot A (B - C) = hsDot A B - hsDot A C := by
  rw [hsDot_comm, hsDot_sub, hsDot_comm B, hsDot_comm C]

theorem hsDot_add' (A B C : Matrix I J ℝ) : hsDot A (B + C) = hsDot A B + hsDot A C := by
  rw [hsDot_comm, hsDot_add, hsDot_comm B, hsDot_comm C]

theorem hsDot_smul' (t : ℝ) (A B : Matrix I J ℝ) : hsDot A (t • B) = t * hsDot A B := by
  rw [hsDot_comm, hsDot_smul, hsDot_comm B]

/-- Bound on the squared operator norm. -/
def opSq (S : Matrix I J ℝ) (b : ℝ) : Prop :=
  ∀ z : J → ℝ, (∑ i, (S *ᵥ z) i ^ 2) ≤ b * ∑ j, z j ^ 2

theorem opSq.mul {S : Matrix I J ℝ} {b : ℝ} (h : opSq S b) (A : Matrix J K ℝ) :
    energy (S * A) ≤ b * energy A := by
  unfold energy
  rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [Finset.mul_sum]
  exact sum_le_sum fun k _ => h (A.col k)

/-- Schur on absolute row and column sums with arbitrary positive square
roots of the row and column masses. -/
structure schurBound (S : Matrix I J ℝ) (b : ℝ) (r : I → ℝ) (s : J → ℝ) : Prop where
  row : ∀ i, ∑ j, |S i j| * s j ≤ b * r i
  col : ∀ j, ∑ i, |S i j| * r i ≤ b * s j

theorem schurBound.flip {S : Matrix I J ℝ} {b : ℝ} {r : I → ℝ} {s : J → ℝ}
    (h : schurBound S b r s) : schurBound Sᵀ b s r := ⟨h.col, h.row⟩

theorem schurBound.op {S : Matrix I J ℝ} {b : ℝ} {r : I → ℝ} {s : J → ℝ}
    (h : schurBound S b r s) (_hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (hb : 0 ≤ b) :
    opSq S (b ^ 2) := by
  intro z
  have hh (i : I) : (S *ᵥ z) i ^ 2 ≤ ∑ j, b * (|S i j| * r i) * (z j ^ 2 / s j) := by
    have hu : (S *ᵥ z) i ^ 2 ≤ (∑ j, |S i j| * s j) * ∑ j, |S i j| * (z j ^ 2 / s j) := by
      change (∑ j, S i j * z j) ^ 2 ≤ _
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun j _ => mul_nonneg (abs_nonneg _) (hs j).le
      · exact fun j _ => mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hs j).le)
      · intro j _
        have := hs j
        rw [mul_pow, mul_mul_mul_comm, ← sq, sq_abs]
        exact le_of_eq (by field_simp)
    apply (hu.trans (mul_le_mul_of_nonneg_right (h.row i) (sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hs j).le)))).trans
    rw [Finset.mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  apply (sum_le_sum (s := univ) (fun i _ => hh i)).trans
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.col j) hb)
    (div_nonneg (sq_nonneg _) (hs j).le)).trans
  have := hs j
  exact le_of_eq (by field_simp)

variable [DecidableEq I]

/-- The diagonal multipliers of the inverse. -/
def invWeight (l : ℝ) (S : Matrix I J ℝ) (i : I) := (1 - l * spectrumOf S i)⁻¹

def res (l : ℝ) (S : Matrix I J ℝ) : Matrix I I ℝ :=
  (rotate S)ᵀ * diagonal (invWeight l S) * rotate S

def resProduct (l : ℝ) (S : Matrix I J ℝ) : Matrix I I ℝ := S * Sᵀ * res l S

def small (l : ℝ) (S : Matrix I J ℝ) : Prop :=
  ∀ i, l * spectrumOf S i ≤ 1 / 4

theorem small_of_op {l b : ℝ} {S : Matrix I J ℝ}
    (h : opSq Sᵀ b) (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4) : small l S := by
  intro i
  have hh := h (rotate S i)
  have he : ∑ j, rotate S i j ^ 2 = 1 := by
    change rowSq (rotate S) i = 1
    rw [rowSq_eq, rotate_right, Matrix.one_apply, ite_eq_left rfl]
  rw [he, mul_one] at hh
  have hs : spectrumOf S i = ∑ j, (Sᵀ *ᵥ rotate S i) j ^ 2 := by
    rw [← diagonal_apply_eq (spectrumOf S) i, ← rotate_diagonal, ← rowSq_eq, mulVec_transpose]
    rfl
  rw [hs]
  exact (mul_le_mul_of_nonneg_left hh hl).trans hb

theorem res_symm (l : ℝ) (S : Matrix I J ℝ) : (res l S)ᵀ = res l S := by
  rw [res, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

theorem res_left {l : ℝ} {S : Matrix I J ℝ} (h : small l S) :
    (1 - l • (S * Sᵀ)) * res l S = 1 := by
  let O := rotate S
  have ho : Oᵀ * O = 1 := rotate_left S
  have ho' : O * Oᵀ = 1 := rotate_right S
  have hx : O * (S * Sᵀ) * Oᵀ = diagonal (spectrumOf S) := diag_gram S
  have he : O * (1 - l • (S * Sᵀ)) * Oᵀ =
      diagonal (fun i => 1 - l * spectrumOf S i) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, ho', Matrix.smul_mul,
      hx, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    rfl
  have ht : diagonal (fun i => 1 - l * spectrumOf S i) * diagonal (invWeight l S) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by linarith [h i])
  rw [← he] at ht
  have hy := congrArg (fun M : Matrix I I ℝ => Oᵀ * M * O) ht
  simp only [← Matrix.mul_assoc, ho, Matrix.one_mul, Matrix.mul_one] at hy
  unfold res
  simpa only [O, Matrix.mul_assoc] using hy

theorem res_right {l : ℝ} {S : Matrix I J ℝ} (h : small l S) :
    res l S * (1 - l • (S * Sᵀ)) = 1 := by
  have hh := congrArg Matrix.transpose (res_left h)
  simpa only [transpose_mul, transpose_sub, transpose_smul, transpose_transpose, res_symm,
    transpose_one] using hh

theorem res_eq {l : ℝ} {S : Matrix I J ℝ} (h : small l S) :
    res l S = 1 + l • resProduct l S := by
  have hh := res_left h
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hh
  exact sub_eq_iff_eq_add.mp hh

theorem product_comm {l : ℝ} {S : Matrix I J ℝ} (h : small l S) (hl : 0 < l) :
    res l S * (S * Sᵀ) = resProduct l S := by
  have hh := res_right h
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at hh
  have he := hh.symm.trans (res_eq h)
  exact smul_right_injective _ hl.ne' (add_left_cancel he)

theorem product_symm {l : ℝ} {S : Matrix I J ℝ} (h : small l S) (hl : 0 < l) :
    (resProduct l S)ᵀ = resProduct l S := by
  rw [resProduct, transpose_mul, res_symm, transpose_mul, transpose_transpose]
  exact product_comm h hl

theorem res_energy {l : ℝ} {S : Matrix I J ℝ} (h : small l S) (A : Matrix I K ℝ) :
    energy (res l S * A) ≤ 4 * energy A := by
  have ho : (rotate S)ᵀᵀ * (rotate S)ᵀ = 1 := by rw [transpose_transpose, rotate_right]
  rw [res, Matrix.mul_assoc, Matrix.mul_assoc, energy_left _ ho]
  conv_rhs => rhs; rw [← energy_left _ (rotate_left S) A]
  simp only [energy, diagonal_mul, mul_pow, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hx : 0 < 1 - l * spectrumOf S i := by linarith [h i]
  have hi : invWeight l S i ≤ 2 := by
    rw [invWeight, inv_eq_one_div, div_le_iff₀ hx]
    linarith [h i]
  have hu := pow_le_pow_left₀ (show 0 ≤ invWeight l S i from (inv_pos.mpr hx).le) hi 2
  exact mul_le_mul_of_nonneg_right (hu.trans (by norm_num)) (sq_nonneg _)

end Entangled.Spectral
