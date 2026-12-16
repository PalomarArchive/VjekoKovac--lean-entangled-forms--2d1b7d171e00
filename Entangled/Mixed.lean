module

public import Entangled.MixedBlock

/-!
# Mixed Gram terms in the product lemma

The proof of the mixed trace bound expands both regularized Sylvester
factorizations. The two main terms on the same side use the row estimate
for RM. Opposite sides use the operator estimate. One error costs a row
bound for R, two errors use its pointwise bound.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K N L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype N] [Fintype L]

omit [Fintype I] in
theorem rowLen_bound {F : Matrix I K ℝ} {a : ℝ} (ha : 0 ≤ a)
    {i : I} (h : rowSq F i ≤ a ^ 2) : rowLen F i ≤ a :=
  Real.sqrt_le_iff.mpr ⟨ha,h⟩

omit [Fintype I] in
theorem weight_bound {B D : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) (he : ∀ i, rowSq D i ≤ 1)
    (i j : I) : |(B * Dᵀ) i j| ≤ 1 := by
  apply (row_cross B D i j).trans
  have h₁ : rowLen B i ≤ 1 := rowLen_bound zero_le_one (by simpa using hb i)
  have h₂ : rowLen D j ≤ 1 := rowLen_bound zero_le_one (by simpa using he j)
  exact (mul_le_of_le_one_right (rowLen_nonneg _ _) h₂).trans h₁

theorem mixed_add_left (R W : Matrix I I ℝ) (r : I → ℝ) (X Y V : Matrix I I ℝ) :
    mixedPair R W r (X + Y) V = mixedPair R W r X V + mixedPair R W r Y V := by
  simp only [mixedPair, Matrix.add_apply, add_mul, add_div, mul_add, sum_add_distrib]

theorem mixed_add_right (R W : Matrix I I ℝ) (r : I → ℝ) (X Y V : Matrix I I ℝ) :
    mixedPair R W r V (X + Y) = mixedPair R W r V X + mixedPair R W r V Y := by
  simp only [mixedPair, Matrix.add_apply, add_mul, add_div, mul_add, sum_add_distrib]

theorem abs_hs_CS (F G : Matrix I J ℝ) :
    ∑ i, ∑ j, |F i j| * |G i j| ≤ hsNorm F * hsNorm G := by
  have hh := hs_CS (Matrix.of fun i j => |F i j|) (Matrix.of fun i j => |G i j|)
  simp only [hsNorm, energy, of_apply, sq_abs] at hh
  exact (le_abs_self _).trans hh

variable [DecidableEq I]

theorem single_error {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {H : Matrix I K ℝ} (hh : ∀ i, rowSq H i ≤ r i ^ 2)
    {W : Matrix I I ℝ} (hw : ∀ i j, |W i j| ≤ 1)
    (E : Matrix I I ℝ) (U : Matrix I K ℝ) {A : Matrix I L ℝ}
    (ha : ∀ i, rowSq A i ≤ r i ^ 2) {δ : ℝ} (hd : 0 < δ) :
    |mixedPair (logMatrix δ A) W r (Real.sqrt δ • E) (U * Hᵀ)| ≤
      2 * (hsNorm E * hsNorm U) := by
  let R := logMatrix δ A
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rows_CS E U) (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hi := hr i
  have hu := rowLen_nonneg U i
  have hR : Real.sqrt δ * rowLen R i ≤ 2 * r i := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (rowLen_nonneg _ _))
      (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hd.le, rowLen_sq, mul_pow]
    exact (logMatrix_row A hd i).trans (by nlinarith [ha i])
  have hc : ∑ j, |R i j| * |E i j| ≤ rowLen R i * rowLen E i := by
    simpa only [rowLen, rowSq, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun j => |R i j|) (fun j => |E i j|)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ Real.sqrt δ * rowLen U i / r i * ∑ j, |R i j| * |E i j| := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j _
      have hj := hr j
      have hh' := (row_cross U H i j).trans
        (mul_le_mul_of_nonneg_left (rowLen_bound hj.le (hh j)) hu)
      simp only [abs_mul, abs_div, Matrix.smul_apply, smul_eq_mul, abs_of_pos hi, abs_of_pos hj,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      apply le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hh' (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
          (hw i j) (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ r i * r j))
        (abs_nonneg _))
      change |R i j| * _ ≤ _
      exact le_of_eq (by field_simp)
    _ ≤ Real.sqrt δ * rowLen U i / r i * (rowLen R i * rowLen E i) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (Real.sqrt δ * rowLen R i) * (rowLen E i * rowLen U i / r i) := by ring
    _ ≤ (2 * r i) * (rowLen E i * rowLen U i / r i) := mul_le_mul_of_nonneg_right hR
      (div_nonneg (mul_nonneg (rowLen_nonneg _ _) hu) hi.le)
    _ = _ := by field_simp

theorem double_error {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {W : Matrix I I ℝ} (hw : ∀ i j, |W i j| ≤ 1)
    (E D : Matrix I I ℝ) {A : Matrix I L ℝ}
    (ha : ∀ i, rowSq A i ≤ r i ^ 2) {δ : ℝ} (hd : 0 < δ) :
    |mixedPair (logMatrix δ A) W r (Real.sqrt δ • E) (Real.sqrt δ • D)| ≤
      hsNorm E * hsNorm D := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (abs_hs_CS E D)
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have hi := hr i
  have hj := hr j
  have h := logMatrix_point A hd (fun k => (hr k).le) ha i j
  simp only [abs_mul, abs_div, Matrix.smul_apply, smul_eq_mul, abs_of_pos hi, abs_of_pos hj,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_mul_mul_comm (Real.sqrt δ) _ (Real.sqrt δ), Real.mul_self_sqrt hd.le, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  calc
    _ = (δ * |logMatrix δ A i j|) * |W i j| * (|E i j| * |D i j|) := by ring
    _ ≤ (r i * r j) * 1 * (|E i j| * |D i j|) := mul_le_mul_of_nonneg_right
      (mul_le_mul h (hw i j) (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

omit [Fintype I] [DecidableEq I] in
theorem abs_three {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) :
    |x + y + z| ≤ a + b + c :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)

omit [DecidableEq I] in
theorem mixed_flip {R W : Matrix I I ℝ} (hr : Rᵀ = R) (hw : Wᵀ = W)
    (r : I → ℝ) (V U : Matrix I I ℝ) :
    mixedPair R W r V Uᵀ = mixedPair R W r Vᵀ U := by
  simpa only [transpose_transpose] using mixed_transpose_eq hr hw r Vᵀ U

theorem single_error_flip {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {H : Matrix I K ℝ} (hh : ∀ i, rowSq H i ≤ r i ^ 2)
    {W : Matrix I I ℝ} (hw : ∀ i j, |W i j| ≤ 1) (hw' : Wᵀ = W)
    (E : Matrix I I ℝ) (U : Matrix I K ℝ) {A : Matrix I L ℝ}
    (ha : ∀ i, rowSq A i ≤ r i ^ 2) {δ : ℝ} (hd : 0 < δ) :
    |mixedPair (logMatrix δ A) W r (Real.sqrt δ • E) (U * Hᵀ)ᵀ| ≤
      2 * (hsNorm E * hsNorm U) := by
  rw [mixed_flip (logMatrix_symm δ A) hw', transpose_smul]
  simpa only [hsNorm, energy_transpose] using single_error hr hh hw Eᵀ U ha hd

/-- All nine pairings at once. The B and D rows are unperturbed and
perturbed copies of the other factors. The weights may be correlated. -/
theorem nine_terms {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : Matrix I J ℝ} (hf : ∀ i, rowSq F i ≤ r i ^ 2)
    {H : Matrix I K ℝ} (hh : ∀ i, rowSq H i ≤ r i ^ 2)
    {B D : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) (he : ∀ i, rowSq D i ≤ 1)
    (hw : (B * Dᵀ)ᵀ = B * Dᵀ)
    {A : Matrix I L ℝ} (ha : ∀ i, rowSq A i ≤ r i ^ 2) (hm : dominated (triple r F H D) A)
    {δ : ℝ} (hd : 0 < δ)
    (T : Matrix I J ℝ) (U : Matrix I K ℝ) (E Z : Matrix I I ℝ) :
    |mixedPair (logMatrix δ A) (B * Dᵀ) r
      (T * Fᵀ + (T * Fᵀ)ᵀ + Real.sqrt δ • E)
      (U * Hᵀ + (U * Hᵀ)ᵀ + Real.sqrt δ • Z)| ≤
      4 * logSize δ A * ((hsNorm T + hsNorm E) * (hsNorm U + hsNorm Z)) := by
  let R := logMatrix δ A
  let W := B * Dᵀ
  let X := T * Fᵀ
  let Y := U * Hᵀ
  let E' := Real.sqrt δ • E
  let Z' := Real.sqrt δ • Z
  let C := logSize δ A
  have hr' : Rᵀ = R := logMatrix_symm δ A
  have h11 : |mixedPair R W r X Y| ≤ C * (hsNorm T * hsNorm U) :=
    same_side hr F H hb D T U ha hm hd
  have h12 : |mixedPair R W r X Yᵀ| ≤ C * (hsNorm T * hsNorm U) := by
    unfold Y
    rw [transpose_mul, transpose_transpose]
    exact opposite_sides hr hf hh hb he T U A hd
  have h21 : |mixedPair R W r Xᵀ Y| ≤ C * (hsNorm T * hsNorm U) :=
    (mixed_flip hr' hw r X Y).symm ▸ h12
  have h22 : |mixedPair R W r Xᵀ Yᵀ| ≤ C * (hsNorm T * hsNorm U) := by
    rw [mixed_transpose_eq hr' hw]
    exact h11
  have h13 : |mixedPair R W r X Z'| ≤ 2 * (hsNorm Z * hsNorm T) := by
    rw [mixed_comm]
    exact single_error hr hf (weight_bound hb he) Z T ha hd
  have h23 : |mixedPair R W r Xᵀ Z'| ≤ 2 * (hsNorm Z * hsNorm T) := by
    rw [mixed_comm]
    exact single_error_flip hr hf (weight_bound hb he) hw Z T ha hd
  have h31 : |mixedPair R W r E' Y| ≤ 2 * (hsNorm E * hsNorm U) :=
    single_error hr hh (weight_bound hb he) E U ha hd
  have h32 : |mixedPair R W r E' Yᵀ| ≤ 2 * (hsNorm E * hsNorm U) :=
    single_error_flip hr hh (weight_bound hb he) hw E U ha hd
  have h33 : |mixedPair R W r E' Z'| ≤ hsNorm E * hsNorm Z :=
    double_error hr (weight_bound hb he) E Z ha hd
  change |mixedPair R W r (X + Xᵀ + E') (Y + Yᵀ + Z')| ≤ 4 * C * _
  simp only [mixed_add_left, mixed_add_right]
  apply (abs_three (abs_three h11 h21 h31) (abs_three h12 h22 h32)
    (abs_three h13 h23 h33)).trans
  have hc : 1 ≤ C := one_le_logSize hd A
  have htz := mul_nonneg (hsNorm_nonneg T) (hsNorm_nonneg Z)
  have heu := mul_nonneg (hsNorm_nonneg E) (hsNorm_nonneg U)
  have hez := mul_nonneg (hsNorm_nonneg E) (hsNorm_nonneg Z)
  nlinarith only [le_mul_of_one_le_left htz hc, le_mul_of_one_le_left heu hc,
    le_mul_of_one_le_left hez hc, hez]

theorem convenient_factor {δ : ℝ} (hd : 0 < δ)
    (F : Matrix I J ℝ) (V : Matrix I I ℝ) (hv : Vᵀ = V) :
    ∃ (T : Matrix I J ℝ) (E : Matrix I I ℝ),
      V = T * Fᵀ + (T * Fᵀ)ᵀ + Real.sqrt δ • E ∧
        hsNorm T + hsNorm E ≤ Real.sqrt (8 * gramHessian δ F V) := by
  obtain ⟨T,E,he,hb⟩ := gram_factorization hd F V hv
  refine ⟨T,E,?_,?_⟩
  · rw [transpose_mul, transpose_transpose, add_comm (T * Fᵀ)]
    exact he
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (hsNorm T - hsNorm E), hsNorm_sq T, hsNorm_sq E]

/-- Matrix bound for a term with at least two changed columns. The
variables not on those two edges are grouped into D. The choice B = D
gives the mixed coefficient for arbitrary real column directions. -/
theorem mixed_trace {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : Matrix I J ℝ} (hf : ∀ i, rowSq F i ≤ r i ^ 2)
    {H : Matrix I K ℝ} (hh : ∀ i, rowSq H i ≤ r i ^ 2)
    {B D : Matrix I N ℝ} (hb : ∀ i, rowSq B i ≤ 1) (he : ∀ i, rowSq D i ≤ 1)
    (hw : (B * Dᵀ)ᵀ = B * Dᵀ)
    {A : Matrix I L ℝ} (ha : ∀ i, rowSq A i ≤ r i ^ 2) (hm : dominated (triple r F H D) A)
    {δ : ℝ} (hd : 0 < δ)
    {V U : Matrix I I ℝ} (hv : Vᵀ = V) (hu : Uᵀ = U) :
    |logPair δ A (Matrix.of fun i j =>
      V i j * U i j * (B * Dᵀ) i j / (r i * r j))| ≤
      32 * logSize δ A * Real.sqrt (gramHessian δ F V * gramHessian δ H U) := by
  obtain ⟨T,E,heq,ht⟩ := convenient_factor hd F V hv
  obtain ⟨S,Z,hzq,hs⟩ := convenient_factor hd H U hu
  rw [logPair_sum]
  change |mixedPair (logMatrix δ A) (B * Dᵀ) r V U| ≤ _
  conv_lhs => rw [heq, hzq]
  apply (nine_terms hr hf hh hb he hw ha hm hd T S E Z).trans
  have hl := zero_le_one.trans (one_le_logSize hd A)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul ht hs
    (add_nonneg (hsNorm_nonneg S) (hsNorm_nonneg Z)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hl)).trans
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (gramHessian_nonneg hd F V)),
    mul_mul_mul_comm (8 : ℝ) _ 8, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 * 8),
    Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 8)]
  exact le_of_eq (by ring)
end Entangled.Spectral
