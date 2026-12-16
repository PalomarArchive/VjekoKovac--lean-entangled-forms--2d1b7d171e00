module

public import Entangled.LargeProjection

/-!
# Schur's test in the normalized cell basis

With a left mass function μ and a right mass function ν take p = √μ,
q = √ν. Multiplying the kernel by p on the left and q on the right
gives its matrix in the normalized basis. Positive cells suffice.
-/

open Matrix Finset
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A C : Type*} [Fintype A] [Fintype C]

/-- Row and column estimates for absolute values. -/
structure Schur (Z : Matrix A C ℝ) (t : ℝ) : Prop where
  bound : 0 ≤ t
  weights : ∃ (p : A → ℝ) (q : C → ℝ), (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧
    (∀ i, ∑ j, |Z i j| * q j ≤ t * p i) ∧ (∀ j, ∑ i, |Z i j| * p i ≤ t * q j)

theorem schur_normalized (Z : A → C → ℝ) (p : A → ℝ) (q : C → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) {t : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, ∑ j, |Z i j| * q j ^ 2 ≤ t)
    (hc : ∀ j, ∑ i, |Z i j| * p i ^ 2 ≤ t) :
    Schur (Matrix.of fun i j => p i * Z i j * q j) t := by
  refine ⟨ht,p,q,hp,hq,?_,?_⟩
  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_right (hr i) (hp i).le)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro j _
    rw [of_apply, abs_mul, abs_mul, abs_of_pos (hp i), abs_of_pos (hq j)]
    exact le_of_eq (by ring)
  · intro j
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc j) (hq j).le)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rw [of_apply, abs_mul, abs_mul, abs_of_pos (hp i), abs_of_pos (hq j)]
    exact le_of_eq (by ring)

variable {Z : Matrix A C ℝ} {t : ℝ}

theorem Schur.square (hz : Schur Z t) (v : C → ℝ) :
    (∑ i, (∑ j, Z i j * v j) ^ 2) ≤ t ^ 2 * ∑ j, v j ^ 2 := by
  obtain ⟨ht,p,q,hp,hq,hr,hc⟩ := hz
  calc
    _ ≤ ∑ i, (t * p i) * ∑ j, |Z i j| * (v j ^ 2 / q j) := by
      apply sum_le_sum
      intro i _
      have h₀ (j) : 0 ≤ |Z i j| * (v j ^ 2 / q j) :=
        mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hq j).le)
      apply le_trans _ (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun j _ => h₀ j))
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (abs_nonneg _) (hq j).le)
        (fun j _ => h₀ j)
      intro j _
      have hj := hq j
      apply le_of_eq
      rw [mul_pow, mul_mul_mul_comm, ← sq, sq_abs, mul_div_cancel₀ _ hj.ne']
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (hc j)
        (mul_nonneg ht (div_nonneg (sq_nonneg (v j)) (hq j).le))
      rw [Finset.mul_sum] at h
      have hj := hq j
      apply le_trans _ (h.trans_eq (show t * (v j ^ 2 / q j) * (t * q j) =
        t ^ 2 * v j ^ 2 by field_simp))
      exact le_of_eq (sum_congr rfl fun _ _ => by ring)

variable [DecidableEq C]

theorem Schur.spec_le (hz : Schur Z t) (j : C) : spec Z j ≤ t ^ 2 := by
  let e : Matrix C Unit ℝ := Matrix.of fun i _ => if i = j then 1 else 0
  let v : Matrix C Unit ℝ := (rotate Zᵀ)ᵀ * e
  have he : rotate Zᵀ * v = e := by
    rw [show v = (rotate Zᵀ)ᵀ * e from rfl, ← Matrix.mul_assoc, rotate_right, Matrix.one_mul]
  have hv : energy v = 1 := by
    rw [← energy_left _ (rotate_left Zᵀ), he]
    simp [e,energy]
  have h : energy (Z * v) ≤ t ^ 2 * energy v := by
    simpa only [energy, Fintype.sum_unique, Matrix.mul_apply] using hz.square (fun i => v i ())
  rw [hv, mul_one, product_energy, he] at h
  simpa [e] using h

/-- All modes of an edge satisfying the stated Schur bounds survive. -/
theorem Schur.cut_eq (hz : Schur Z t) : cut Z t = Z := by
  have hd : diagonal (fun i => keep t (spec Z i)) = (1 : Matrix C C ℝ) := by
    ext i j
    simp [diagonal_apply, keep, hz.spec_le, Matrix.one_apply]
  rw [cut, small, hd, Matrix.mul_one, rotate_left, Matrix.mul_one]

end Entangled.Modes
