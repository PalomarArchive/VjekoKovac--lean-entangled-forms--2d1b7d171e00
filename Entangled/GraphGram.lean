module

public import Entangled.Matrix

/-!
# Comparing the row Hessians of two blocks in §3

The blocks can have different sets of columns. A bound on the row Gram
matrices controls the two resolvents in the Hessian integral separately.
The intermediate quadratic form for X is obtained by minimizing
‖y‖² + ‖Xᵀ(v-y)‖²/t over the common row space. No inverse of X is used.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Finset Matrix MeasureTheory Set

variable {I J K L P : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype P]
    {c δ t : ℝ}

theorem gramOrder.join {X : Matrix I J ℝ} {Y : Matrix I K ℝ}
    {X' : Matrix I L ℝ} {Y' : Matrix I P ℝ}
    (h : gramOrder c X Y) (h' : gramOrder c X' Y') :
    gramOrder c (X.fromCols X') (Y.fromCols Y') := by
  intro z
  simp only [vecMul_fromCols, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add]
  exact add_le_add (h z) (h' z)

variable [DecidableEq J]

/-- A normal equation for the optimizing vector of the inverse form. -/
theorem inverse_normal (F : Matrix J I ℝ) (ht : 0 < t) (v : J → ℝ) :
    ∃ z, v - F *ᵥ (z ᵥ* F) = t • z ∧ directForm F t z = inverseForm F t v := by
  let w (i : J) := (rotate F *ᵥ v) i / (t + spectrumOf F i)
  let z := (rotate F)ᵀ *ᵥ w
  have he : rotate F *ᵥ z = w := by
    rw [show z = (rotate F)ᵀ *ᵥ w from rfl, mulVec_mulVec, rotate_right, one_mulVec]
  have hh : rotate F *ᵥ (F *ᵥ (z ᵥ* F)) = diagonal (spectrumOf F) *ᵥ w := by
    rw [← rotate_diagonal, ← mulVec_mulVec, mulVec_transpose, ← vecMul_vecMul,
      ← mulVec_transpose (rotate F), mulVec_mulVec]
  refine ⟨z, ?_, ?_⟩
  · have hinj : Function.Injective (Matrix.mulVec (rotate F)) := by
      refine Function.LeftInverse.injective (g := Matrix.mulVec (rotate F)ᵀ) ?_
      intro u
      rw [mulVec_mulVec, rotate_left, one_mulVec]
    apply hinj
    rw [mulVec_sub, hh, mulVec_smul, he]
    ext i
    rw [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have := spectrum_nonneg F i
    unfold w
    field_simp
    ring
  · rw [direct_rotate, he]
    unfold inverseForm w
    apply sum_congr rfl
    intro i _
    have := spectrum_nonneg F i
    field_simp

theorem row_inverse_le (X : Matrix I J ℝ) (ht : 0 < t) (v y : I → ℝ) :
    inverseForm Xᵀ t (v ᵥ* X) ≤ y ⬝ᵥ y + (∑ j, ((v-y) ᵥ* X) j ^ 2) / t := by
  obtain ⟨z,hv,hz⟩ := form_optimizer Xᵀ ht (v ᵥ* X)
  let u := X *ᵥ z
  have hf : 2 * (y ⬝ᵥ u) ≤ y ⬝ᵥ y + u ⬝ᵥ u := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (y i - u i)]
  have hg : 2 * (((v-y) ᵥ* X) ⬝ᵥ z) ≤ (∑ j, ((v-y) ᵥ* X) j ^ 2) / t + t * (z ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    field_simp
    nlinarith only [sq_nonneg (((v-y) ᵥ* X) j - t * z j)]
  have hp : t * (z ⬝ᵥ z) + u ⬝ᵥ u = inverseForm Xᵀ t (v ᵥ* X) := by
    simpa only [directForm, vecMul_transpose, dotProduct, sq, u] using hz
  have he : (v ᵥ* X) ⬝ᵥ z = ((v-y) ᵥ* X) ⬝ᵥ z + y ⬝ᵥ u := by
    rw [sub_vecMul, sub_dotProduct, show u = X *ᵥ z from rfl, dotProduct_mulVec, sub_add_cancel]
  linarith only [hf,hg,hp,he,hv]

theorem row_inverse_eq (X : Matrix I J ℝ) (ht : 0 < t) (v : I → ℝ) :
    ∃ y : I → ℝ, y ⬝ᵥ y + (∑ j, ((v-y) ᵥ* X) j ^ 2) / t = inverseForm Xᵀ t (v ᵥ* X) := by
  obtain ⟨z,hv,hz⟩ := inverse_normal Xᵀ ht (v ᵥ* X)
  rw [vecMul_transpose, mulVec_transpose, ← sub_vecMul] at hv
  refine ⟨X *ᵥ z, ?_⟩
  rw [hv, ← hz, directForm, vecMul_transpose, add_comm]
  congr 1
  · simp only [Finset.sum_div, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  · simp only [dotProduct, sq]

variable [DecidableEq K]

theorem row_inverse_order {X : Matrix I J ℝ} {Y : Matrix I K ℝ}
    (hc : 1 ≤ c) (h : gramOrder c X Y) (ht : 0 < t) (v : I → ℝ) :
    inverseForm Xᵀ t (v ᵥ* X) ≤ c * inverseForm Yᵀ t (v ᵥ* Y) := by
  obtain ⟨y,hy⟩ := row_inverse_eq Y ht v
  refine (row_inverse_le X ht v y).trans ?_
  rw [← hy, mul_add, ← mul_div_assoc]
  exact add_le_add (le_mul_of_one_le_left (sum_nonneg fun _ _ => mul_self_nonneg _) hc)
    (div_le_div_of_nonneg_right (h _) ht.le)

/-- The two row operators need not have the same column labels. -/
def rowDensity (X : Matrix I J ℝ) (Z : Matrix I K ℝ) (D : Matrix I I ℝ) (t : ℝ) :=
  ∑ i, ∑ j, ((rotate Xᵀ * (Xᵀ * D * Z) * (rotate Zᵀ)ᵀ) i j) ^ 2 /
    ((t + spectrumOf Xᵀ i) * (t + spectrumOf Zᵀ j))

theorem rowDensity_transpose (X : Matrix I J ℝ) (Z : Matrix I K ℝ)
    (D : Matrix I I ℝ) (t : ℝ) :
    rowDensity X Z D t = rowDensity Z X Dᵀ t := by
  have he : rotate Zᵀ * (Zᵀ * Dᵀ * X) * (rotate Xᵀ)ᵀ =
      (rotate Xᵀ * (Xᵀ * D * Z) * (rotate Zᵀ)ᵀ)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  unfold rowDensity
  rw [he, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [transpose_apply, mul_comm (t + spectrumOf Xᵀ i)]

theorem rowDensity_inverse (X : Matrix I J ℝ) (Z : Matrix I K ℝ)
    (D : Matrix I I ℝ) (t : ℝ) :
    rowDensity X Z D t =
    ∑ j, inverseForm Xᵀ t (((D * Z * (rotate Zᵀ)ᵀ).col j) ᵥ* X) / (t + spectrumOf Zᵀ j) := by
  unfold rowDensity inverseForm
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [div_div, ← mulVec_transpose X, ← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col]
  simp only [Matrix.mul_assoc, Matrix.col_apply]

theorem rowDensity_order {X : Matrix I J ℝ} {Y : Matrix I K ℝ}
    (hc : 1 ≤ c) (h : gramOrder c X Y) (ht : 0 < t)
    [DecidableEq L] (Z : Matrix I L ℝ) (D : Matrix I I ℝ) :
    rowDensity X Z D t ≤ c * rowDensity Y Z D t := by
  rw [rowDensity_inverse, rowDensity_inverse, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_div_assoc]
  have := spectrum_nonneg Zᵀ j
  exact div_le_div_of_nonneg_right (row_inverse_order hc h ht _) (by positivity)

/-- Adding copies of columns changes the Hessian by at most the square
of the factor in the quadratic form comparison of the row Gram matrices. -/
theorem rowHessian_gramOrder {X : Matrix I J ℝ} {Y : Matrix I K ℝ}
    (hd : 0 < δ) (hc : 1 ≤ c) (h : gramOrder c X Y) (D : Matrix I I ℝ) :
    rowHessian δ X D ≤ c ^ 2 * rowHessian δ Y D := by
  unfold rowHessian gramHessian
  erw [hessian_density, hessian_density, ← integral_const_mul]
  apply setIntegral_mono_on (density_integrable hd (spectrum_nonneg Xᵀ) _)
    ((density_integrable hd (spectrum_nonneg Yᵀ) _).const_mul _) measurableSet_Ioi
  intro t ht
  change rowDensity X X D t ≤ c ^ 2 * rowDensity Y Y D t
  rw [sq, mul_assoc]
  apply (rowDensity_order hc h (hd.trans ht) X D).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc)
  rw [rowDensity_transpose, rowDensity_transpose Y Y]
  exact rowDensity_order hc h (hd.trans ht) Y Dᵀ

end Entangled.Spectral
