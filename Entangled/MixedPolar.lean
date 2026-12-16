module

public import Entangled.MixedColumn

/-!
# Polarization and mixed coefficients

We prove the inequalities for the explicit quadratic and mixed expressions
in the proof of the product lemma. Identifying these expressions with
derivatives of the matrix logarithm is a separate calculus question.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset MeasureTheory Set

variable {E I J L : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L]

def polarization (δ : ℝ) (A : Matrix I L ℝ) (X Y : Matrix I I ℝ) :=
  (gramHessian δ A (X + Y) - gramHessian δ A (X - Y)) / 4

omit [DecidableEq I] in
theorem density_quadratic (s : I → ℝ) (X Y : Matrix I I ℝ) (a t : ℝ) :
    density s (X + a • Y) t =
      a ^ 2 * density s Y t + (a / 2) * (density s (X + Y) t - density s (X - Y) t) +
        density s X t := by
  simp only [density, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold integrand
  ring

omit [DecidableEq I] in
theorem hessian_quadratic {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    {δ : ℝ} (hd : 0 < δ) (X Y : Matrix I I ℝ) (a : ℝ) :
    hessian δ s (X + a • Y) =
      a ^ 2 * hessian δ s Y + (a / 2) * (hessian δ s (X + Y) - hessian δ s (X - Y)) +
        hessian δ s X := by
  have hi (V : Matrix I I ℝ) : IntegrableOn (density s V) (Ioi δ) := density_integrable hd hs V
  have h1 := (hi Y).const_mul (a ^ 2)
  have h2 : IntegrableOn (fun t => density s (X + Y) t - density s (X - Y) t) (Ioi δ) :=
    (hi _).sub (hi _)
  have h3 := h2.const_mul (a / 2)
  erw [hessian_density, hessian_density, hessian_density, hessian_density, hessian_density,
    ← integral_sub (hi (X + Y)) (hi (X - Y)), ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h3, ← integral_add (h1.add h3) (hi X)]
  exact integral_congr_ae (Filter.Eventually.of_forall (density_quadratic s X Y a))

theorem gram_quadratic {δ : ℝ} (hd : 0 < δ) (A : Matrix I L ℝ) (X Y : Matrix I I ℝ)
    (a : ℝ) :
    gramHessian δ A (X + a • Y) = gramHessian δ A Y * (a * a) +
      (2 * polarization δ A X Y) * a + gramHessian δ A X := by
  unfold polarization gramHessian
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  erw [hessian_quadratic (spectrum_nonneg A) hd]
  ring

/-- The discriminant argument includes both degenerate quadratic forms. -/
theorem polarization_bound {δ : ℝ} (hd : 0 < δ) (A : Matrix I L ℝ) (X Y : Matrix I I ℝ) :
    |polarization δ A X Y| ≤ Real.sqrt (gramHessian δ A X * gramHessian δ A Y) := by
  have hh := discrim_le_zero (fun a =>
    (gram_quadratic hd A X Y a) ▸ (gramHessian_nonneg hd A (X + a • Y)))
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  unfold discrim at hh
  linarith only [hh]

theorem polarized_bound {δ U V : ℝ} (hd : 0 < δ) {A : Matrix I L ℝ}
    {X Y : Matrix I I ℝ} (hx : gramHessian δ A X ≤ 24 * logSize δ A * U)
    (hy : gramHessian δ A Y ≤ 24 * logSize δ A * V) :
    |polarization δ A X Y| ≤ 24 * logSize δ A * Real.sqrt (U * V) := by
  have hl := zero_le_one.trans (one_le_logSize hd A)
  apply (polarization_bound hd A X Y).trans
  apply (Real.sqrt_le_sqrt (mul_le_mul hx hy (gramHessian_nonneg hd A Y)
    ((gramHessian_nonneg hd A X).trans hx))).trans
  rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Coefficient for two distinct edges in the same block. -/
def mixedCoefficient (δ : ℝ) (A : Matrix I L ℝ) (r : I → ℝ) (F : E → Matrix I J ℝ)
    (s : Finset E) (d : E → J → ℝ) (e f : E) :=
  logPair δ A (word r F s (chooseDir d {e,f})) +
    polarization δ A (word r F s (chooseDir d {e})) (word r F s (chooseDir d {f}))

theorem mixed_coefficient {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {A : Matrix I L ℝ} (ha : ∀ i, rowSq A i ≤ (2 * r i) ^ 2) (hm : dominated (block r F s) A)
    {δ : ℝ} (hd : 0 < δ) {e f : E} (he : e ∈ s) (hg : f ∈ s) (hne : e ≠ f)
    (d : E → J → ℝ) :
    |mixedCoefficient δ A r F s d e f| ≤ 152 * logSize δ A *
      Real.sqrt (gramHessian δ (F e) (corr (F e) (d e)) *
        gramHessian δ (F f) (corr (F f) (d f))) := by
  have hw (a) (ha' : a ∈ (s.erase e).erase f) (j : J) : |chooseDir d {e,f} a j| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp ha'
    simp [chooseDir, h₁, (mem_erase.mp h₂).1]
  have hh := word_mixed hr hf ha hm hd (le_refl 1) he hg hne _ hw
  have he' : chooseDir d {e,f} e = d e := by simp [chooseDir]
  have hg' : chooseDir d {e,f} f = d f := by simp [chooseDir]
  rw [he', hg', one_pow, mul_one] at hh
  have hp := polarized_bound hd (word_pure hr hf hm hd he d).2 (word_pure hr hf hm hd hg d).2
  unfold mixedCoefficient
  apply (abs_add_le _ _).trans
  linarith only [hh,hp]

/-- Edges in distinct blocks have zero mixed Gram coefficient. -/
theorem different_blocks {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s t : Finset E} (hf : ∀ e i, rowSq (F e) i ≤ r i ^ 2)
    {A : Matrix I L ℝ} (hs : dominated (block r F s) A) (ht : dominated (block r F t) A)
    {δ : ℝ} (hd : 0 < δ) {e f : E} (he : e ∈ s) (hg : f ∈ t) (d : E → J → ℝ) :
    |polarization δ A (word r F s (chooseDir d {e})) (word r F t (chooseDir d {f}))| ≤
      24 * logSize δ A * Real.sqrt (gramHessian δ (F e) (corr (F e) (d e)) *
        gramHessian δ (F f) (corr (F f) (d f))) :=
  polarized_bound hd (word_pure hr (fun i _ => hf i) hs hd he d).2
    (word_pure hr (fun i _ => hf i) ht hd hg d).2
end Entangled.Spectral
