module

public import Entangled.MixedRareRow

/-!
# Resolvent variation in column measures

Here S and F are the original and modified exceptional matrices. The
first variation in their Gram matrix is U = FFᵀ − SSᵀ. The unexceptional
Gram matrix changes by V + W, comprising linear and higher order terms.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
  {l b : ℝ} {S F : Matrix I J ℝ}

def jump (l : ℝ) (S F : Matrix I J ℝ) := resProduct l F - resProduct l S

theorem jump_symm (hl : 0 < l) (hs : small l S) (hf : small l F) :
    (jump l S F)ᵀ = jump l S F := by
  rw [jump, transpose_sub, product_symm hf hl, product_symm hs hl]

theorem jump_aux (hl : 0 < l) (hs : small l S) (hf : small l F)
    {U : Matrix I I ℝ} (hu : U = F * Fᵀ - S * Sᵀ) :
    (1 - l • (F * Fᵀ)) * jump l S F = U * res l S := by
  rw [jump, Matrix.mul_sub, ← product_comm hf hl, ← Matrix.mul_assoc, res_left hf,
    Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hu, Matrix.sub_mul]
  have he : F * Fᵀ * res l S = F * Fᵀ + l • (F * Fᵀ * resProduct l S) := by
    conv_lhs => rw [res_eq hs]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [he, ← show resProduct l S = S * Sᵀ * res l S from rfl]
  abel

theorem jump_eq (hl : 0 < l) (hs : small l S) (hf : small l F)
    {U : Matrix I I ℝ} (hu : U = F * Fᵀ - S * Sᵀ) :
    jump l S F = res l F * U * res l S := by
  rw [Matrix.mul_assoc, ← jump_aux hl hs hf hu, ← Matrix.mul_assoc, res_right hf, Matrix.one_mul]

theorem jump_quadratic (hl : 0 < l) (hs : small l S) (hf : small l F)
    {U : Matrix I I ℝ} (hu : U = F * Fᵀ - S * Sᵀ) :
    jump l S F - res l S * U * res l S =
      l • (jump l S F * ((1 - l • (F * Fᵀ)) * jump l S F)) := by
  have he : res l F - res l S = l • jump l S F := by
    rw [res_eq hf, res_eq hs, jump, smul_sub]
    abel
  rw [jump_aux hl hs hf hu, ← Matrix.smul_mul, ← he, Matrix.sub_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← jump_eq hl hs hf hu]

theorem sandwich_energy (hs : small l S) (hf : small l F) (U : Matrix I I ℝ) :
    energy (res l F * U * res l S) ≤ 16 * energy U := by
  rw [Matrix.mul_assoc]
  have hx := res_energy hs Uᵀ
  rw [← energy_transpose (res l S * Uᵀ), transpose_mul, res_symm,
    transpose_transpose, energy_transpose] at hx
  linarith only [hx, res_energy hf (U * res l S)]

omit [DecidableEq I] in
theorem hsDot_quadratic (A : Matrix I I ℝ) (ha : Aᵀ = A)
    (N : Matrix I I ℝ) (C : Matrix I K ℝ) :
    hsDot (C * Cᵀ) (A * (N * A)) = hsDot (A * C) (N * (A * C)) := by
  rw [hsDot_right, transpose_transpose, hsDot_left, ha, Matrix.mul_assoc, Matrix.mul_assoc]

theorem quadratic_lower (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4) (hf : opSq Fᵀ b)
    (C : Matrix I K ℝ) :
    (3 / 4 : ℝ) * energy C ≤ hsDot C ((1 - l • (F * Fᵀ)) * C) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hsDot_sub',
    hsDot_smul', ← transpose_transpose F, ← hsDot_left, transpose_transpose, hsDot_self,
    hsDot_self]
  linarith only [mul_le_mul_of_nonneg_left (hf.mul C) hl,
    mul_le_mul_of_nonneg_right hb (energy_nonneg C)]

/-- Exact three-term expansion in the distinguished-edge lemma. -/
theorem rare_remainder (hl : 0 < l) (hs : small l S) (hf : small l F)
    {U V W : Matrix I I ℝ} (hu : U = F * Fᵀ - S * Sᵀ)
    {C D : Matrix I K ℝ} (hv : D * Dᵀ = C * Cᵀ + V + W) :
    rarePotential l F D - rarePotential l S C - hsDot V (resProduct l S) -
        hsDot (C * Cᵀ) (res l S * U * res l S) =
      hsDot W (resProduct l F) + hsDot V (jump l S F) +
        l * hsDot (jump l S F * C) ((1 - l • (F * Fᵀ)) * (jump l S F * C)) := by
  rw [← hsDot_quadratic _ (jump_symm hl hs hf), ← hsDot_smul',
    ← jump_quadratic hl hs hf hu, jump, hsDot_sub', hsDot_sub', hsDot_sub',
    rarePotential, rarePotential, hv, hsDot_add, hsDot_add]
  ring

end Entangled.Spectral
