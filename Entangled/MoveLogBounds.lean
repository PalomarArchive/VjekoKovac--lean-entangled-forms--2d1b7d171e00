module

public import Entangled.MoveLog
public import Entangled.MixedRareLinear

/-!
# Weight and mixed variation coefficients for the trace logarithm

The column direction can be supported on just one block. The ordinary
weight change has no bounded-logarithmic-derivative hypothesis.
For the mixed change this hypothesis is used only in the bound for
the squared Hilbert–Schmidt norm of the tangent matrix.
-/
@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The differentials of the Gram matrix and the directed Gram matrix. -/
def gramMove (F N : Matrix I J ℝ) := F * Nᵀ + N * Fᵀ

def corrMove [DecidableEq J] (F N : Matrix I J ℝ) (z : J → ℝ) :=
  F * diagonal z * Nᵀ + N * diagonal z * Fᵀ

theorem logPair_hs (δ : ℝ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    logPair δ F V = hsDot (logMatrix δ F) V := by
  rw [logPair_sum, hsDot_sum]

theorem logPair_symmetric (δ : ℝ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    logPair δ F Vᵀ = logPair δ F V := by
  rw [logPair_hs, logPair_hs, hsDot_comm, hsDot_transpose (logMatrix_symm δ F), hsDot_comm]

theorem logPair_gramMove (δ : ℝ) (F N : Matrix I J ℝ) :
    logPair δ F (gramMove F N) = 2 * hsDot (logMatrix δ F * F) N := by
  rw [gramMove, logPair_add, show F * Nᵀ = (N * Fᵀ)ᵀ by
    rw [transpose_mul, transpose_transpose], logPair_symmetric, logPair_hs,
    hsDot_right, two_mul]

theorem gramHessian_gramMove {δ : ℝ} (hd : 0 < δ) (F N : Matrix I J ℝ) :
    gramHessian δ F (gramMove F N) ≤ 6 * logSize δ F * energy N := by
  have hh := gram_product_hessian hd (dominated_self F) N 0
  have h0 : energy (0 : Matrix I I ℝ) = 0 := by simp [energy]
  rw [smul_zero, add_zero, h0, mul_zero, add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))
      (energy_nonneg _))

variable [DecidableEq J]

theorem logPair_corr (δ : ℝ) (F : Matrix I J ℝ) (z : J → ℝ) :
    logPair δ F (corr F z) = hsDot (logMatrix δ F * F) (F * diagonal z) := by
  rw [corr, logPair_hs, hsDot_right]

theorem logPair_corrMove (δ : ℝ) (F N : Matrix I J ℝ) (z : J → ℝ) :
    logPair δ F (corrMove F N z) =
      2 * hsDot (logMatrix δ F * F) (N * diagonal z) := by
  rw [corrMove, logPair_add,
    show F * diagonal z * Nᵀ = (N * diagonal z * Fᵀ)ᵀ by
      rw [transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
        Matrix.mul_assoc],
    logPair_symmetric, logPair_hs, hsDot_right, two_mul]

namespace LogControl

variable {F N : Matrix I J ℝ} {r u : I → ℝ} {s v z : J → ℝ} {B e δ : ℝ}
    (h : LogControl F N r s u v z B e)
include h

omit [DecidableEq J] in
theorem plain_coeff (hd : 0 < δ) (hd' : δ ≤ 1/2) {m dm : ℝ} (hm : 0 ≤ m)
    (hdm : |dm| ≤ m * e) :
    |dm * potential δ F + m * logPair δ F (gramMove F N)| ≤
      (B^2 + 4*B) * (3+2*B^2) * Real.log (2/δ) * m * e := by
  have hl := zero_le_one.trans (one_le_logSize hd F)
  have he := h.he
  have hb := h.hB
  have hp := (potential_bounds hd F).2.trans (mul_le_mul_of_nonneg_left h.size hl)
  rw [logPair_gramMove]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul m, abs_of_nonneg hm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (potential_bounds hd F).1]
  refine (add_le_add (mul_le_mul hdm hp (potential_bounds hd F).1 (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.plain_pairing hd)
      (by norm_num)) hm)).trans ?_
  calc
    _ = (B^2 + 4*B) * logSize δ F * m * e := by ring
    _ ≤ _ := by
      rw [mul_assoc (B^2 + 4*B) (3+2*B^2)]
      gcongr
      exact logSize_budget hd hd' F h.size

theorem polar_coeff (hd : 0 < δ) (hd' : δ ≤ 1/2) (hvel : ∀ i j, u i + v j ≤ B) :
    |polarization δ F (gramMove F N) (corr F z)| ≤
      Real.sqrt (12 * B ^ 2 * (3+2*B^2) *
        (Real.log (2/δ) * e * gramHessian δ F (corr F z))) := by
  have hl := zero_le_one.trans (one_le_logSize hd F)
  apply (polarization_bound hd _ _ _).trans
  apply Real.sqrt_le_sqrt
  have hq := (gramHessian_gramMove hd F N).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (logSize_budget hd hd' F h.size)
      (show (0:ℝ) ≤ 6 by norm_num)) (h.variation_energy hvel)
        (energy_nonneg _) (by have := (logSize_budget hd hd' F h.size); linarith))
  refine (mul_le_mul_of_nonneg_right hq (gramHessian_nonneg hd F (corr F z))).trans_eq ?_
  ring

theorem mixed_coeff (hd : 0 < δ) (hd' : δ ≤ 1/2) {m dm : ℝ} (hm : 0 ≤ m)
    (hdm : |dm| ≤ m * e) (hvel : ∀ i j, u i + v j ≤ B) :
    |dm * logPair δ F (corr F z) +
      m * (polarization δ F (gramMove F N) (corr F z) + logPair δ F (corrMove F N z))| ≤
      (B^2 + 4*B) * (3+2*B^2) * Real.log (2/δ) * m * e +
      m * Real.sqrt (12 * B ^ 2 * (3+2*B^2) *
        (Real.log (2/δ) * e * gramHessian δ F (corr F z))) := by
  have he := h.he
  have hb := h.hB
  rw [mul_add, add_comm (m * polarization _ _ _ _), ← add_assoc,
    logPair_corr, logPair_corrMove]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul m, abs_of_nonneg hm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (add_le_add (mul_le_mul hdm (h.first_pairing hd) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mixed_pairing hd)
        (by norm_num)) hm)).trans ?_
    calc
      _ = (B^2 + 4*B) * logSize δ F * m * e := by ring
      _ ≤ _ := by
        rw [mul_assoc (B^2 + 4*B) (3+2*B^2)]
        gcongr
        exact logSize_budget hd hd' F h.size
  · rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (h.polar_coeff hd hd' hvel) hm

end LogControl
end Entangled.Spectral
