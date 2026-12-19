module

public import Entangled.PlaneRowWindow

/-!
# Row squares from a concatenation

Use the off-diagonal split before summing the columns. Each original
factor has a bounded weighted column sum. The two error factors can
therefore be estimated using just their Hilbert–Schmidt norms. This
also treats the exterior weight of §3 when its endpoints are in
different blocks.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Real

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {δ B : ℝ}
    {X : Matrix I J ℝ} {Y : Matrix I K ℝ} {w : J → K → ℝ}

def pairEnergy (w : J → K → ℝ) (Z : Matrix J K ℝ) : ℝ :=
  ∑ j, ∑ k, w j k * Z j k ^ 2

theorem pairEnergy_transpose (w : J → K → ℝ) (Z : Matrix J K ℝ) :
    pairEnergy (Function.swap w) Zᵀ = pairEnergy w Z := by
  unfold pairEnergy
  rw [sum_comm]
  rfl

theorem pairEnergy_aux (hw : ∀ j k, 0 ≤ w j k)
    (hx : ∀ k, ∑ j, w j k * rowSq Xᵀ j ≤ B) (T : Matrix I K ℝ) :
    pairEnergy w (Xᵀ * T) ≤ B * energy T := by
  unfold pairEnergy
  rw [sum_comm, ← energy_transpose T]
  unfold energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hx k) (rowSq_nonneg Tᵀ k))
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc, Matrix.mul_apply]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (hw j k)

theorem pairEnergy_three (hw : ∀ j k, 0 ≤ w j k) (hd : 0 < δ)
    (hu : ∀ j k, w j k * δ ≤ B) (F G Z : Matrix J K ℝ) :
    pairEnergy w (F + G + √δ • Z) ≤ 3 * (pairEnergy w F + pairEnergy w G + B * energy Z) := by
  simp only [pairEnergy, energy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  have h := norm_add_three_sq (F j k) (G j k) (√δ * Z j k)
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt hd.le] at h
  linarith only [mul_le_mul_of_nonneg_left h (hw j k),
    mul_le_mul_of_nonneg_right (hu j k) (sq_nonneg (Z j k))]

theorem pairEnergy_hessian [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (hd : 0 < δ) (hb : 0 ≤ B) (hw : ∀ j k, 0 ≤ w j k)
    (hu : ∀ j k, w j k * δ ≤ B)
    (hx : ∀ k, ∑ j, w j k * rowSq Xᵀ j ≤ B)
    (hy : ∀ j, ∑ k, w j k * rowSq Yᵀ k ≤ B) (d : I → ℝ) :
    pairEnergy w (Xᵀ * diagonal d * Y) ≤
      12 * B * rowHessian δ (X.fromCols Y) (diagonal d) := by
  obtain ⟨T,R,Z,he,hb'⟩ := off_diagonal_split hd X Y (diagonal d) (diagonal_transpose _)
  rw [he]
  refine (pairEnergy_three hw hd hu _ _ _).trans ?_
  have hr := pairEnergy_aux (X := Y) (w := Function.swap w) (fun k j => hw j k) hy R
  rw [← pairEnergy_transpose w (Rᵀ * Y), transpose_mul, transpose_transpose]
  linarith only [pairEnergy_aux hw hx T, hr, mul_le_mul_of_nonneg_left hb' hb]

/-- For unweighted products the sum of column squares is the energy. -/
theorem plain_pair_hessian [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (hd : 0 < δ) (hb : δ ≤ B) (hx : energy X ≤ B) (hy : energy Y ≤ B) (d : I → ℝ) :
    energy (Xᵀ * diagonal d * Y) ≤
      12 * B * rowHessian δ (X.fromCols Y) (diagonal d) := by
  have hh := pairEnergy_hessian (X := X) (Y := Y) (w := fun _ _ => 1) hd (hd.le.trans hb)
    (fun _ _ => zero_le_one) (fun _ _ => (one_mul δ).trans_le hb)
    (fun _ => by simpa only [one_mul, rowSq, energy] using (energy_transpose X).trans_le hx)
    (fun _ => by simpa only [one_mul, rowSq, energy] using (energy_transpose Y).trans_le hy) d
  simpa only [pairEnergy, one_mul, energy] using hh

end Entangled.Spectral
