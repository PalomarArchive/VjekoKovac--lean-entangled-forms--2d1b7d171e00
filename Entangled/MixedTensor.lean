module

public import Entangled.Mixed

/-!
# Products of arbitrary finite sets of edges

The index type J can be chosen the same on all edges by adjoining zero
columns. The column of a block is a function from its edge set to J.
All row masses may differ. The normalization convention is that r i
is the square root of the mass, so F e i j / r i includes only the
column normalization. Zero-mass rows can be discarded.
-/

@[expose] public noncomputable section

namespace Entangled.Spectral
open Matrix Finset

section Gram
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem gram_quad (A : Matrix I J ℝ) (z : I → ℝ) :
    (∑ k, (z ᵥ* A) k ^ 2) = z ⬝ᵥ (A * Aᵀ) *ᵥ z := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  simp only [dotProduct, sq]

theorem dominated_congr {F : Matrix I J ℝ} {M : Matrix I K ℝ} {A : Matrix I L ℝ}
    (he : F * Fᵀ = M * Mᵀ) (h : dominated M A) : dominated F A := by
  intro z
  rw [gram_quad, he, ← gram_quad]
  exact h z

theorem dominated_right (F : Matrix I J ℝ) (H : Matrix I K ℝ) :
    dominated H (fromCols F H) := by
  intro z
  rw [Fintype.sum_sum_type]
  simp only [vecMul, dotProduct, fromCols_apply_inl, fromCols_apply_inr]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem dominated_half {F : Matrix I J ℝ} {A : Matrix I L ℝ}
    (h : dominated F A) : dominated ((1 / 2 : ℝ) • F) A := by
  intro z
  apply le_trans _ (h z)
  rw [vecMul_smul]
  apply sum_le_sum
  intro j _
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)

end Gram

section Tensor
variable {E I J L : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]

/-- Diagonal column multiplier, without the identity term. -/
def corr (F : Matrix I J ℝ) (d : J → ℝ) := F * diagonal d * Fᵀ

theorem corr_entry (F : Matrix I J ℝ) (d : J → ℝ) (i j : I) :
    corr F d i j = ∑ k, F i k * d k * F j k := by
  simp only [corr, Matrix.mul_apply (M := F * diagonal d), mul_diagonal, transpose_apply]

theorem corr_one (F : Matrix I J ℝ) : corr F 1 = F * Fᵀ := by
  rw [corr, diagonal_one', Matrix.mul_one]

theorem corr_symm (F : Matrix I J ℝ) (d : J → ℝ) : (corr F d)ᵀ = corr F d := by
  rw [corr, transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

theorem corr_add (F : Matrix I J ℝ) (d c : J → ℝ) :
    corr F (d + c) = corr F d + corr F c := by
  ext i j
  simp only [Matrix.add_apply, corr_entry, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

/-- Outside factors with a diagonal multiplier on each remaining edge. -/
def grouped (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    (d : E → J → ℝ) : Matrix I (s → J) ℝ :=
  Matrix.of fun i k => ∏ e : s, F e.val i (k e) * d e.val (k e) / r i

/-- Block matrix, including the row normalization once. -/
def block (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E) : Matrix I (s → J) ℝ :=
  Matrix.of fun i k => r i * grouped r F s 1 i k

/-- Multiaffine Gram expression with arbitrary real coefficients. -/
def word (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    (d : E → J → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => r i * r j *
    ∏ e ∈ s, corr (F e) (d e) i j / (r i * r j)

theorem grouped_cross (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    (d : E → J → ℝ) (i j : I) :
    (grouped r F s d * (grouped r F s 1)ᵀ) i j =
      ∏ e ∈ s, corr (F e) (d e) i j / (r i * r j) := by
  rw [Matrix.mul_apply, prod_subtype s (p := fun e => e ∈ s) (fun _ => Iff.rfl)]
  simp only [corr_entry, Finset.sum_div]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro k _
  rw [transpose_apply]
  simp only [grouped, of_apply, Pi.one_apply, mul_one, ← Finset.prod_mul_distrib,
    div_mul_div_comm]

theorem block_gram (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E) :
    block r F s * (block r F s)ᵀ = word r F s 1 := by
  ext i j
  rw [word, of_apply, ← grouped_cross, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [block, of_apply, transpose_apply]
  ring

omit [DecidableEq J] in
theorem grouped_row {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} (s : Finset E) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {d : E → J → ℝ} {c : ℝ} (_hc : 1 ≤ c) (hd : ∀ e ∈ s, ∀ k, |d e k| ≤ c)
    (i : I) : rowSq (grouped r F s d) i ≤ (c ^ s.card) ^ 2 := by
  have he : rowSq (grouped r F s d) i =
      ∏ e : s, ∑ k, (F e.val i k * d e.val k / r i) ^ 2 := by
    rw [Fintype.prod_sum]
    simp only [rowSq, grouped, of_apply, Finset.prod_pow]
  rw [he, ← Fintype.card_coe, pow_right_comm, ← card_univ, ← prod_const (s := univ)]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro e _
  have hi := hr i
  simp only [div_pow, mul_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity), mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hf e.val e.property i) (sq_nonneg c))
  unfold rowSq
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hd e.val e.property k) 2

omit [DecidableEq J] in
theorem grouped_unit {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} (s : Finset E) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (i : I) : rowSq (grouped r F s 1) i ≤ 1 := by
  simpa only [one_pow] using grouped_row hr s hf (d := 1) (le_refl 1) (by simp) i

omit [DecidableEq J] in
theorem block_row {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} (s : Finset E) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (i : I) : rowSq (block r F s) i ≤ r i ^ 2 := by
  simp only [rowSq, block, of_apply, mul_pow, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (grouped_unit hr s hf i)

theorem word_two {r : I → ℝ} (hr : ∀ i, 0 < r i) (F : E → Matrix I J ℝ)
    {s : Finset E} {e f : E} (he : e ∈ s) (hf : f ∈ s) (hne : e ≠ f)
    (d : E → J → ℝ) (i j : I) :
    word r F s d i j = corr (F e) (d e) i j * corr (F f) (d f) i j *
      (grouped r F ((s.erase e).erase f) d * (grouped r F ((s.erase e).erase f) 1)ᵀ) i j /
        (r i * r j) := by
  have hfe : f ∈ s.erase e := mem_erase.mpr ⟨hne.symm,hf⟩
  rw [word, of_apply, grouped_cross, ← Finset.mul_prod_erase _ _ he,
    ← Finset.mul_prod_erase _ _ hfe]
  have hi := hr i
  have hj := hr j
  field_simp

theorem triple_gram {r : I → ℝ} (hr : ∀ i, 0 < r i) (F : E → Matrix I J ℝ)
    {s : Finset E} {e f : E} (he : e ∈ s) (hf : f ∈ s) (hne : e ≠ f) :
    let M := triple r (F e) (F f) (grouped r F ((s.erase e).erase f) 1)
    M * Mᵀ = block r F s * (block r F s)ᵀ := by
  dsimp only
  rw [block_gram]
  ext i j
  rw [triple_cross, word_two hr F he hf hne]
  simp only [Pi.one_apply, corr_one]

theorem one_gram {r : I → ℝ} (hr : ∀ i, 0 < r i) (F : E → Matrix I J ℝ)
    {s : Finset E} {e : E} (he : e ∈ s) :
    let M := rowTensor (F e) (grouped r F (s.erase e) 1)
    M * Mᵀ = block r F s * (block r F s)ᵀ := by
  dsimp only
  rw [block_gram, ← rowTensor_gram]
  ext i j
  rw [hadamard_apply, grouped_cross, word, of_apply, ← Finset.mul_prod_erase _ _ he]
  simp only [Pi.one_apply, corr_one]
  have hi := hr i
  have hj := hr j
  field_simp

end Tensor
end Entangled.Spectral
