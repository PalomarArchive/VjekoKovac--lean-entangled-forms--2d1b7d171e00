module

public import Entangled.MixedLog

/-!
# The two main terms of the mixed column estimate

In orthonormal coordinates a product of two row kernels must be divided
by the square root r of the row mass. The other column variables are
grouped as B, with their column masses already absorbed. The multiplier d
on this group can depend on all its column variables.
-/

@[expose] public noncomputable section

namespace Entangled.Spectral
open Matrix Finset

variable {I J K N L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype N] [Fintype L]

def hsNorm (A : Matrix I J ℝ) := Real.sqrt (energy A)
def rowLen (A : Matrix I J ℝ) (i : I) := Real.sqrt (rowSq A i)

theorem hsNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _
omit [Fintype I] in
theorem rowLen_nonneg (A : Matrix I J ℝ) (i : I) : 0 ≤ rowLen A i := Real.sqrt_nonneg _

theorem hsNorm_sq (A : Matrix I J ℝ) : hsNorm A ^ 2 = energy A :=
  Real.sq_sqrt (energy_nonneg _)
omit [Fintype I] in
theorem rowLen_sq (A : Matrix I J ℝ) (i : I) : rowLen A i ^ 2 = rowSq A i :=
  Real.sq_sqrt (rowSq_nonneg _ _)

omit [Fintype I] in
theorem row_cross (F G : Matrix I J ℝ) (i j : I) :
    |(F * Gᵀ) i j| ≤ rowLen F i * rowLen G j := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (rowLen_nonneg _ _) (rowLen_nonneg _ _))).mp
  rw [sq_abs, mul_pow, rowLen_sq, rowLen_sq, Matrix.mul_apply]
  exact sum_mul_sq_le_sq_mul_sq _ (F i) (G j)

theorem rows_CS (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    (∑ i, rowLen F i * rowLen G i) ≤ hsNorm F * hsNorm G := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (rowLen F) (rowLen G)
  simp only [rowLen_sq] at hh
  exact hh

theorem hs_CS (F G : Matrix I J ℝ) :
    |∑ i, ∑ j, F i j * G i j| ≤ hsNorm F * hsNorm G := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (rows_CS F G)
  apply sum_le_sum
  intro i _
  exact row_cross F G i i

def triple (r : I → ℝ) (F : Matrix I J ℝ) (H : Matrix I K ℝ)
    (B : Matrix I N ℝ) : Matrix I (J × K × N) ℝ :=
  Matrix.of fun i t => F i t.1 * H i t.2.1 * B i t.2.2 / r i

omit [Fintype I] in
theorem triple_row (r : I → ℝ) (F : Matrix I J ℝ) (H : Matrix I K ℝ)
    (B : Matrix I N ℝ) (i : I) :
    rowSq (triple r F H B) i = rowSq F i * rowSq H i * rowSq B i / r i ^ 2 := by
  simp only [rowSq, triple, of_apply, Fintype.sum_prod_type, div_pow, mul_pow]
  simp only [← Finset.sum_div]
  rw [Finset.sum_mul, Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum _ _ (F i j ^ 2), Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

omit [Fintype I] in
theorem triple_row_bound {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (F : Matrix I J ℝ) (H : Matrix I K ℝ)
    {B : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) (i : I) :
    rowLen (triple r F H B) i ≤ rowLen F i * rowLen H i / r i := by
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg
    (mul_nonneg (rowLen_nonneg _ _) (rowLen_nonneg _ _)) (hr i).le, ?_⟩
  rw [triple_row, div_pow, mul_pow, rowLen_sq, rowLen_sq]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (rowSq_nonneg _ _) (rowSq_nonneg _ _)) (hb i)) (sq_nonneg _)

theorem triple_energy {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (F : Matrix I J ℝ) {H : Matrix I K ℝ} (hh : ∀ i, rowSq H i ≤ r i ^ 2)
    {B : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) :
    hsNorm (triple r F H B) ≤ hsNorm F := by
  apply Real.sqrt_le_sqrt
  change (∑ i, rowSq (triple r F H B) i) ≤ ∑ i, rowSq F i
  apply sum_le_sum
  intro i _
  rw [triple_row, div_le_iff₀ (pow_pos (hr i) 2)]
  exact (mul_le_of_le_one_right (mul_nonneg (rowSq_nonneg _ _) (rowSq_nonneg _ _)) (hb i)).trans
    (mul_le_mul_of_nonneg_left (hh i) (rowSq_nonneg _ _))

theorem triple_energy' {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : Matrix I J ℝ} (hf : ∀ i, rowSq F i ≤ r i ^ 2) (H : Matrix I K ℝ)
    {B : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) :
    hsNorm (triple r F H B) ≤ hsNorm H := by
  apply Real.sqrt_le_sqrt
  change (∑ i, rowSq (triple r F H B) i) ≤ ∑ i, rowSq H i
  apply sum_le_sum
  intro i _
  rw [triple_row, div_le_iff₀ (pow_pos (hr i) 2), mul_comm (rowSq F i)]
  exact (mul_le_of_le_one_right (mul_nonneg (rowSq_nonneg _ _) (rowSq_nonneg _ _)) (hb i)).trans
    (mul_le_mul_of_nonneg_left (hf i) (rowSq_nonneg _ _))

def mixedPair (R W : Matrix I I ℝ) (r : I → ℝ) (V U : Matrix I I ℝ) :=
  ∑ i, ∑ j, R i j * (V i j * U i j * W i j / (r i * r j))

theorem mixed_comm (R W : Matrix I I ℝ) (r : I → ℝ) (V U : Matrix I I ℝ) :
    mixedPair R W r V U = mixedPair R W r U V := by
  unfold mixedPair
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (V _ _)]

theorem mixed_transpose_eq {R W : Matrix I I ℝ} (hr : Rᵀ = R) (hw : Wᵀ = W)
    (r : I → ℝ) (V U : Matrix I I ℝ) :
    mixedPair R W r Vᵀ Uᵀ = mixedPair R W r V U := by
  unfold mixedPair
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hr' : R j i = R i j := congrArg (fun M : Matrix I I ℝ => M i j) hr
  have hw' : W j i = W i j := congrArg (fun M : Matrix I I ℝ => M i j) hw
  rw [transpose_apply, transpose_apply, hr', hw', mul_comm (r j)]

omit [Fintype I] in
theorem triple_cross (r : I → ℝ) (F T : Matrix I J ℝ) (H U : Matrix I K ℝ)
    (B D : Matrix I N ℝ) (i j : I) :
    (triple r F H B * (triple r T U D)ᵀ) i j =
      (F * Tᵀ) i j * (H * Uᵀ) i j * (B * Dᵀ) i j / (r i * r j) := by
  simp only [Matrix.mul_apply, transpose_apply, triple, of_apply, Fintype.sum_prod_type,
    div_mul_div_comm, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum _ _ (F i a * T j a), Finset.sum_mul]
  apply sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  ring

theorem mixed_as_cross (R : Matrix I I ℝ) (r : I → ℝ)
    (F T : Matrix I J ℝ) (H U : Matrix I K ℝ) (B D : Matrix I N ℝ) :
    mixedPair R (B * Dᵀ) r (F * Tᵀ) (H * Uᵀ) =
      ∑ i, ∑ j, triple r F H B i j * (R * triple r T U D) i j := by
  unfold mixedPair
  apply sum_congr rfl
  intro i _
  simp only [← triple_cross r F T H U B D, Matrix.mul_apply (M := R)]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [transpose_apply]
  ring

variable [DecidableEq I]

/-- Opposite sides in the product expansion. -/
theorem opposite_sides {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : Matrix I J ℝ} (hf : ∀ i, rowSq F i ≤ r i ^ 2)
    {H : Matrix I K ℝ} (hh : ∀ i, rowSq H i ≤ r i ^ 2)
    {B D : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) (he : ∀ i, rowSq D i ≤ 1)
    (T : Matrix I J ℝ) (U : Matrix I K ℝ) (A : Matrix I L ℝ) {δ : ℝ} (hd : 0 < δ) :
    |mixedPair (logMatrix δ A) (B * Dᵀ) r (T * Fᵀ) (H * Uᵀ)| ≤
      logSize δ A * (hsNorm T * hsNorm U) := by
  have hl := zero_le_one.trans (one_le_logSize hd A)
  rw [mixed_as_cross, mul_left_comm]
  apply (hs_CS _ _).trans
  apply mul_le_mul (triple_energy hr T hh hb) _ (hsNorm_nonneg _) (hsNorm_nonneg _)
  have he' := logMatrix_op A hd (triple r F U D)
  apply le_trans _ (mul_le_mul_of_nonneg_left (triple_energy' hr hf U he) hl)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hl (hsNorm_nonneg _))).mp
  rw [hsNorm_sq, mul_pow, hsNorm_sq]
  exact he'

/-- Terms on the same side are estimated by rows of R M. -/
theorem same_side {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (F : Matrix I J ℝ) (H : Matrix I K ℝ) {B : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1)
    (D : Matrix I N ℝ) (T : Matrix I J ℝ) (U : Matrix I K ℝ) {A : Matrix I L ℝ}
    (ha : ∀ i, rowSq A i ≤ r i ^ 2) (hm : dominated (triple r F H D) A)
    {δ : ℝ} (hd : 0 < δ) :
    |mixedPair (logMatrix δ A) (B * Dᵀ) r (T * Fᵀ) (U * Hᵀ)| ≤
      logSize δ A * (hsNorm T * hsNorm U) := by
  have hl := zero_le_one.trans (one_le_logSize hd A)
  rw [mixed_as_cross]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rows_CS T U) hl)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply (row_cross (triple r T U B) (logMatrix δ A * triple r F H D) i i).trans
  have h : rowLen (logMatrix δ A * triple r F H D) i ≤ logSize δ A * r i := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hl (hr i).le, ?_⟩
    rw [mul_pow]
    exact (logMatrix_block hm hd i).trans (mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _))
  apply (mul_le_mul (triple_row_bound hr T U hb i) h (rowLen_nonneg _ _)
    (div_nonneg (mul_nonneg (rowLen_nonneg _ _) (rowLen_nonneg _ _)) (hr i).le)).trans
  have hi := hr i
  exact le_of_eq (by field_simp)

end Entangled.Spectral
