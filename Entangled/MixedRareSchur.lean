module

public import Entangled.MixedRareFinite

/-!
# Kernel bounds for the actual exceptional resolvent

A maximum of the weighted absolute row sums replaces the geometric
series estimate. The proof uses the same contraction factor 1/4 as in
the paper. This also supplies the kernel hypotheses of the finite
column estimate.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {r : I → ℝ} {s : J → ℝ} {S : Matrix I J ℝ} {l b δ k : ℝ}

omit [Fintype I] [Fintype K] in
theorem abs_product (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (j : K) :
    |(A * B) i j| ≤ ∑ t, |A i t| * |B t j| := by
  rw [Matrix.mul_apply]
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun t => A i t * B t j) univ

omit [Fintype I] in
theorem row_product {t : K → ℝ} (ht : ∀ j, 0 ≤ t j)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (hb : ∀ j, ∑ k, |B j k| * t k ≤ b * s j)
    (i : I) : ∑ k, |(A * B) i k| * t k ≤ b * ∑ j, |A i j| * s j := by
  apply (sum_le_sum (s := univ) (fun k _ =>
    mul_le_mul_of_nonneg_right (abs_product A B i k) (ht k))).trans
  simp only [Finset.sum_mul, mul_assoc]
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← Finset.mul_sum, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

theorem gram_schur (hr : ∀ i, 0 < r i) (hb : 0 ≤ b) (h : schurBound S b r s) (i : I) :
    ∑ j, |(S * Sᵀ) i j| * r j ≤ b ^ 2 * r i := by
  apply (row_product (fun j => (hr j).le) S Sᵀ h.flip.row i).trans
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.row i) hb

theorem gram_point (h : schurBound S b r s) (hk : 0 ≤ k)
    (he : ∀ i j, |S i j| ≤ k * (r i * s j)) (hr : ∀ i, 0 < r i) (i j : I) :
    |(S * Sᵀ) i j| ≤ b * k * (r i * r j) := by
  apply (abs_product S Sᵀ i j).trans
  have hh (t) : |S i t| * |Sᵀ t j| ≤ k * r j * (|S i t| * s t) := by
    rw [transpose_apply]
    apply (mul_le_mul_of_nonneg_left (he j t) (abs_nonneg _)).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := univ) (fun t _ => hh t)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (h.row i) (mul_nonneg hk (hr j).le)).trans
  exact le_of_eq (by ring)

variable [DecidableEq I]

theorem product_eq (hs : small l S) :
    resProduct l S = S * Sᵀ + l • (S * Sᵀ * resProduct l S) := by
  conv_lhs => rw [resProduct, res_eq hs, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

theorem product_row (hr : ∀ i, 0 < r i) (hb : 0 ≤ b) (h : schurBound S b r s)
    (hl : 0 < l) (hlb : l * b ^ 2 ≤ 1 / 4) (hs : small l S) (i : I) :
    ∑ j, |resProduct l S i j| * r j ≤ 2 * b ^ 2 * r i := by
  let P := resProduct l S
  let X := S * Sᵀ
  let a (t : I) := (∑ j, |P t j| * r j) / r t
  obtain ⟨t,_,ht⟩ := exists_max_image univ a ⟨i,mem_univ i⟩
  have hrow (j) : ∑ k, |P j k| * r k ≤ a t * r j :=
    (div_le_iff₀ (hr j)).mp (ht j (mem_univ _))
  have ha : 0 ≤ a t :=
    div_nonneg (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hr j).le) (hr t).le
  have haux (j) : |P t j| * r j ≤ |X t j| * r j + l * (|(X * P) t j| * r j) := by
    have hh : P t j = X t j + l * (X * P) t j := by
      conv_lhs => unfold P; rw [product_eq hs]
      rfl
    rw [hh]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hr j).le).trans
    rw [abs_mul, abs_of_pos hl, add_mul, mul_assoc]
  have hx := sum_le_sum (s := univ) (fun j _ => haux j)
  rw [sum_add_distrib, ← Finset.mul_sum] at hx
  have hu := row_product (fun j => (hr j).le) X P hrow t
  have hz : a t ≤ b ^ 2 + l * (a t * b ^ 2) := by
    apply (div_le_iff₀ (hr t)).mpr
    apply hx.trans
    have hg := gram_schur hr hb h t
    rw [add_mul, mul_assoc l, mul_assoc (a t)]
    exact add_le_add hg (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hg ha)) hl.le)
  have he : a t ≤ 2 * b ^ 2 := by
    linarith only [hz,mul_le_mul_of_nonneg_right hlb ha,ha]
  exact (hrow i).trans (mul_le_mul_of_nonneg_right he (hr i).le)

theorem product_schur (hr : ∀ i, 0 < r i) (hb : 0 ≤ b) (h : schurBound S b r s)
    (hl : 0 < l) (hlb : l * b ^ 2 ≤ 1 / 4) (hs : small l S) :
    schurBound (resProduct l S) (2 * b ^ 2) r r := by
  have hrow := product_row hr hb h hl hlb hs
  refine ⟨hrow, fun i => ?_⟩
  have he (j) : resProduct l S j i = resProduct l S i j := by
    rw [← transpose_apply (resProduct l S) i j, product_symm hs hl]
  simpa only [he] using hrow i

theorem product_point (hr : ∀ i, 0 < r i) (hb : 0 ≤ b) (h : schurBound S b r s)
    (hl : 0 < l) (hlb : l * b ^ 2 ≤ 1 / 4) (hs : small l S)
    (hk : 0 ≤ k) (he : ∀ i j, |S i j| ≤ k * (r i * s j)) (i j : I) :
    |resProduct l S i j| ≤ 2 * b * k * (r i * r j) := by
  have hp := product_schur hr hb h hl hlb hs
  have hg := gram_point h hk he hr
  have hh : |(S * Sᵀ * resProduct l S) i j| ≤ b * k * r i * (2 * b ^ 2 * r j) := by
    apply (abs_product _ _ _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hp.col j)
      (mul_nonneg (mul_nonneg hb hk) (hr i).le))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro t _
    apply (mul_le_mul_of_nonneg_right (hg i t) (abs_nonneg _)).trans
    exact le_of_eq (by ring)
  rw [product_eq hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos hl]
  apply (add_le_add (hg i j) (mul_le_mul_of_nonneg_left hh hl.le)).trans
  have h0 := mul_nonneg (mul_nonneg hb hk) (mul_pos (hr i) (hr j)).le
  linarith only [h0,mul_le_mul_of_nonneg_right hlb h0]

theorem product_kernel (hr : ∀ i, 0 < r i) (ht : ∀ j, 0 < s j)
    (hb : 0 ≤ b) (h : schurBound S b r s)
    (hl : 0 < l) (hlb : l * b ^ 2 ≤ 1 / 4)
    (hk : 0 ≤ k) (he : ∀ i j, |S i j| ≤ k * (r i * s j))
    (hd : 0 < δ) (hd' : δ * k ≤ b) :
    kernelBound r (resProduct l S) δ (2 * b ^ 2) := by
  have hs := small_of_op (h.flip.op ht hr hb) hl.le hlb
  refine ⟨product_schur hr hb h hl hlb hs, fun i j => ?_⟩
  apply (mul_le_mul_of_nonneg_left (product_point hr hb h hl hlb hs hk he i j) hd.le).trans
  have h0 := mul_nonneg hb (mul_pos (hr i) (hr j)).le
  linarith only [mul_le_mul_of_nonneg_right hd' h0]

end Entangled.Spectral
