module

public import Entangled.Matrix

/-!
# Changing the variance at a row in §6.2

In the orthonormal cell basis each matrix entry contains a square root
of the row mass. Retain the remaining factor unchanged, even for
concatenations. This avoids division by a cell mass and applies also to
zero cells. The signed directions carry a separate normalization c.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Real

variable {I J K : Type} {μ ν d z : I → ℝ} {c δ : ℝ}
    {X X' : Matrix I J ℝ} {Y Y' : Matrix I K ℝ}

/-- The two row measures and signed directions before and after the
variance switch, with c = 1 for the raw odd multiplier and 1/√2 for
the unit multiplier used in the graph tests. -/
structure RowSwitch (μ ν d z : I → ℝ) (c : ℝ) : Prop where
  old : ∀ i, 0 ≤ μ i
  new : ∀ i, 0 ≤ ν i
  dom : ∀ i, ν i ≤ √2 * μ i
  signed : ∀ i, μ i * d i = -c * (ν i * z i)

/-- The columns and kernel stay fixed. -/
def SameColumns (μ ν : I → ℝ) (X X' : Matrix I J ℝ) : Prop :=
  ∃ A : Matrix I J ℝ, (∀ i j, X i j = √(μ i) * A i j) ∧ (∀ i j, X' i j = √(ν i) * A i j)

theorem SameColumns.join (h : SameColumns μ ν X X') (g : SameColumns μ ν Y Y') :
    SameColumns μ ν (X.fromCols Y) (X'.fromCols Y') := by
  obtain ⟨A,hA,hA'⟩ := h
  obtain ⟨B,hB,hB'⟩ := g
  exact ⟨A.fromCols B, by rintro i (j|k); exact hA i j; exact hB i k,
    by rintro i (j|k); exact hA' i j; exact hB' i k⟩

theorem SameColumns.smul (h : SameColumns μ ν X X') (a : ℝ) :
    SameColumns μ ν (a • X) (a • X') := by
  obtain ⟨A,hA,hA'⟩ := h
  exact ⟨a • A, fun i j => by rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hA]; ring,
    fun i j => by rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hA']; ring⟩

namespace RowSwitch
variable [Fintype I] (s : RowSwitch μ ν d z c) (h : SameColumns μ ν X X')
include s h

theorem order [Fintype J] : gramOrder (√2) X'ᵀ Xᵀ := by
  obtain ⟨A,hA,hA'⟩ := h
  intro v
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h₁ : (v ᵥ* X'ᵀ) i = √(ν i) * (v ᵥ* Aᵀ) i := by
    simp only [vecMul, dotProduct, transpose_apply, hA', Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have h₀ : (v ᵥ* Xᵀ) i = √(μ i) * (v ᵥ* Aᵀ) i := by
    simp only [vecMul, dotProduct, transpose_apply, hA, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h₁, h₀, mul_pow, mul_pow, sq_sqrt (s.new i), sq_sqrt (s.old i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.dom i) (sq_nonneg _)

variable [DecidableEq I]

theorem signed_product (g : SameColumns μ ν Y Y') :
    Xᵀ * diagonal d * Y = (-c) • (X'ᵀ * diagonal z * Y') := by
  obtain ⟨A,hA,hA'⟩ := h
  obtain ⟨B,hB,hB'⟩ := g
  ext j k
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_diagonal, transpose_apply, hA, hB, hA', hB']
  calc
    _ = μ i * d i * (A i j * B i k) := by
      conv_rhs => rw [← sq_sqrt (s.old i)]
      ring
    _ = _ := by
      rw [s.signed]
      conv_lhs => rw [← sq_sqrt (s.new i)]
      ring

theorem energy_eq [Fintype J] [Fintype K] (g : SameColumns μ ν Y Y') :
    energy (Xᵀ * diagonal d * Y) = c^2 * energy (X'ᵀ * diagonal z * Y') := by
  rw [s.signed_product h g]
  simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, neg_sq, Finset.mul_sum]

theorem hessian [Fintype J] [DecidableEq J] (hd : 0 < δ) :
    rowHessian δ X (diagonal d) ≤ 2 * c^2 * rowHessian δ X' (diagonal z) := by
  rw [rowHessian, rowHessian, s.signed_product h h]
  refine (hessian_order hd (by norm_num : (1:ℝ) ≤ √2) (s.order h) _).trans_eq ?_
  rw [hessian_smul, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), neg_sq, mul_assoc]

end RowSwitch
end Entangled.Spectral
