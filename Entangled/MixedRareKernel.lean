module

public import Entangled.MixedRareColumn

/-!
# Weighted kernel estimates for the exceptional column

The absolute integral and pointwise bounds on P have distinct uses.
The former controls the main terms of the Sylvester factorization.
The latter controls its error after multiplication by δ.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J : Type*} [Fintype I] [Fintype J] {r : I → ℝ} {P : Matrix I I ℝ}
  {m δ : ℝ}

structure kernelBound (r : I → ℝ) (P : Matrix I I ℝ) (δ m : ℝ) : Prop where
  integrals : schurBound P m r r
  point : ∀ i j, δ * |P i j| ≤ m * (r i * r j)

def kernelEnergy (r : I → ℝ) (P V : Matrix I I ℝ) :=
  ∑ i, ∑ j, |P i j| / (r i * r j) * V i j ^ 2

theorem kernelEnergy_flip (r : I → ℝ) (P V : Matrix I I ℝ) :
    kernelEnergy r P (Vᵀ) = kernelEnergy r Pᵀ V := by
  rw [kernelEnergy, kernelEnergy, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [transpose_apply, mul_comm]

theorem kernel_main (hr : ∀ i, 0 < r i) (hp : schurBound P m r r)
    {F : Matrix I J ℝ} (hf : ∀ i, rowSq F i ≤ r i ^ 2) (T : Matrix I J ℝ) :
    kernelEnergy r P (T * Fᵀ) ≤ m * energy T := by
  unfold kernelEnergy energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have h (j : I) : |P i j| / (r i * r j) * (T * Fᵀ) i j ^ 2 ≤
      |P i j| * r j * (rowSq T i / r i) := by
    have hh := (row_cross T F i j).trans
      (mul_le_mul_of_nonneg_left (rowLen_bound (hr j).le (hf j)) (rowLen_nonneg T i))
    have hx := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, mul_pow, rowLen_sq] at hx
    apply (mul_le_mul_of_nonneg_left hx
      (div_nonneg (abs_nonneg _) (mul_pos (hr i) (hr j)).le)).trans
    have := hr i
    have := hr j
    exact le_of_eq (by field_simp)
  apply (sum_le_sum (s := univ) (fun j _ => h j)).trans
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (hp.row i) (div_nonneg (rowSq_nonneg T i) (hr i).le)).trans
  change _ ≤ m * rowSq T i
  have := hr i
  exact le_of_eq (by field_simp)

theorem kernel_error (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hp : kernelBound r P δ m)
    (Z : Matrix I I ℝ) : kernelEnergy r P (Real.sqrt δ • Z) ≤ m * energy Z := by
  simp only [kernelEnergy, energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hd.le,
    Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← mul_assoc, mul_comm _ δ, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (mul_pos (hr i) (hr j))).mpr (hp.point i j)) (sq_nonneg _)

theorem kernel_three (hr : ∀ i, 0 < r i) (P A B C : Matrix I I ℝ) :
    kernelEnergy r P (A + B + C) ≤
      3 * (kernelEnergy r P A + kernelEnergy r P B + kernelEnergy r P C) := by
  simp only [kernelEnergy, Matrix.add_apply, ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← mul_add, ← mul_add, mul_left_comm (3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (abs_nonneg _) (mul_pos (hr i) (hr j)).le)
  nlinarith only [sq_nonneg (A i j - B i j), sq_nonneg (B i j - C i j),
    sq_nonneg (A i j - C i j)]

theorem kernel_bound [DecidableEq I] (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m)
    (hp : kernelBound r P δ m)
    {F : Matrix I J ℝ} (hf : ∀ i, rowSq F i ≤ r i ^ 2)
    {V : Matrix I I ℝ} (hv : Vᵀ = V) :
    kernelEnergy r P V ≤ 24 * m * gramHessian δ F V := by
  obtain ⟨T,Z,he,hb⟩ := gram_factorization hd F V hv
  have h1 := kernel_main hr hp.integrals hf T
  have h2 := kernel_main hr hp.integrals.flip hf T
  rw [← kernelEnergy_flip, transpose_mul, transpose_transpose] at h2
  have h3 := kernel_error hr hd hp Z
  conv_lhs => rw [he]
  apply (kernel_three hr P _ _ _).trans
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hb hm, mul_nonneg hm (energy_nonneg Z)]

theorem kernel_pair (hr : ∀ i, 0 < r i) {V U A : Matrix I I ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i j, |A i j| ≤ c * (|V i j| * |U i j|) / (r i * r j)) :
    |hsDot A P| ≤ c * (kernelEnergy r P V + kernelEnergy r P U) := by
  rw [hsDot_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [kernelEnergy, ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _)).trans
  rw [← mul_add]
  have hh : |V i j| * |U i j| ≤ V i j ^ 2 + U i j ^ 2 := by
    nlinarith [sq_nonneg (|V i j| - |U i j|), sq_abs (V i j), sq_abs (U i j)]
  have hx := mul_le_mul_of_nonneg_left hh (div_nonneg (abs_nonneg (P i j))
    (mul_pos (hr i) (hr j)).le)
  convert mul_le_mul_of_nonneg_left hx hc using 1 ; ring

end Entangled.Spectral
