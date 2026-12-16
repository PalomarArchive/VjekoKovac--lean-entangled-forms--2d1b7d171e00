module

public import Entangled.Triangle

/-!
# Projection estimates on one edge

The spectral projections used in §§3.3–3.4 are defined in the original cell
coordinates. The construction uses the eigensystems of the two Gram matrices.
The intertwining identity below works with repeated singular values and kernels
of arbitrary rectangular shape. No choice of a paired basis is needed.
-/

open Matrix Finset
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

/-- Inner product of real matrices in normalized cell coordinates. -/
def pair (X Y : Matrix A B ℝ) : ℝ := ∑ a, ∑ b, X a b * Y a b

theorem pair_left (F : Matrix A B ℝ) (X : Matrix B C ℝ) (Y : Matrix A C ℝ) :
    pair (F * X) Y = pair X (Fᵀ * Y) := by
  simp only [pair, Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_right (X : Matrix A B ℝ) (F : Matrix B C ℝ) (Y : Matrix A C ℝ) :
    pair (X * F) Y = pair X (Y * Fᵀ) := by
  simp only [pair, Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_symmetric (X Y : Matrix A B ℝ) : pair X Y = pair Y X := by
  simp only [pair, mul_comm]

theorem pair_transpose (X Y : Matrix A B ℝ) : pair Xᵀ Yᵀ = pair X Y := by
  simp only [pair, transpose_apply]
  rw [sum_comm]

theorem pair_self (X : Matrix A B ℝ) : pair X X = energy X := by
  simp only [pair, energy, sq]

theorem pair_add (X Y Z : Matrix A B ℝ) : pair (X + Y) Z = pair X Z + pair Y Z := by
  simp only [pair, Matrix.add_apply, add_mul, sum_add_distrib]

theorem pair_sub (X Y Z : Matrix A B ℝ) : pair (X - Y) Z = pair X Z - pair Y Z := by
  simp only [pair, Matrix.sub_apply, sub_mul, sum_sub_distrib]

theorem pair_smul (c : ℝ) (X Y : Matrix A B ℝ) : pair (c • X) Y = c * pair X Y := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem pair_estimate (X Y : Matrix A B ℝ) : 2 * |pair X Y| ≤ energy X + energy Y := by
  unfold pair energy
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  nlinarith only [sq_nonneg (|X i j| - |Y i j|), sq_abs (X i j), sq_abs (Y i j)]

theorem sub_estimate (X Y : Matrix A B ℝ) :
    energy (X - Y) ≤ 2 * (energy X + energy Y) := by
  simp only [energy, Matrix.sub_apply, ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (X i j + Y i j)]

theorem energy_smul (c : ℝ) (X : Matrix A B ℝ) : energy (c • X) = c ^ 2 * energy X := by
  simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

variable [DecidableEq A]

/-- Squared singular values in right coordinates. -/
def spec (F : Matrix B A ℝ) : A → ℝ := spectrumOf Fᵀ

theorem right_gram (F : Matrix B A ℝ) :
    (rotate Fᵀ) * (Fᵀ * F) = diagonal (spec F) * rotate Fᵀ := by
  rw [spec, ← rotate_diagonal, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, rotate_left, Matrix.mul_one]

/-- Squared norm of a matrix product, evaluated in the right eigenbasis. -/
theorem product_energy (F : Matrix B A ℝ) (Q : Matrix A C ℝ) :
    energy (F * Q) = ∑ i, ∑ j, spec F i * ((rotate Fᵀ * Q) i j) ^ 2 := by
  have he (X Y : Matrix A C ℝ) : pair (rotate Fᵀ * X) (rotate Fᵀ * Y) = pair X Y := by
    rw [pair_left, ← Matrix.mul_assoc, rotate_left, Matrix.one_mul]
  rw [← pair_self, pair_left, ← Matrix.mul_assoc, ← he, ← Matrix.mul_assoc _ (Fᵀ * F),
    right_gram, Matrix.mul_assoc]
  simp only [pair, diagonal_mul, sq, mul_left_comm]

/-- The mask includes zero singular values in the low projection. -/
def keep (t s : ℝ) : ℝ := if s ≤ t ^ 2 then 1 else 0

def small (F : Matrix B A ℝ) (t : ℝ) : Matrix A A ℝ :=
  (rotate Fᵀ)ᵀ * diagonal (fun i => keep t (spec F i)) * rotate Fᵀ

def cut (F : Matrix B A ℝ) (t : ℝ) : Matrix B A ℝ := F * small F t

theorem small_symmetric (F : Matrix B A ℝ) (t : ℝ) : (small F t)ᵀ = small F t := by
  rw [small, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
    Matrix.mul_assoc]

omit [Fintype C] in
theorem small_left (F : Matrix B A ℝ) (t : ℝ) (Q : Matrix A C ℝ) :
    rotate Fᵀ * (small F t * Q) =
       diagonal (fun i => keep t (spec F i)) * (rotate Fᵀ * Q) := by
  rw [small, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rotate_right,
    Matrix.one_mul, Matrix.mul_assoc]

theorem small_idempotent (F : Matrix B A ℝ) (t : ℝ) : small F t * small F t = small F t := by
  have hd : diagonal (fun i => keep t (spec F i)) * diagonal (fun i => keep t (spec F i)) =
      diagonal (fun i => keep t (spec F i)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    simp [keep]
  unfold small
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotate Fᵀ) (rotate Fᵀ)ᵀ, rotate_right, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _), hd]

theorem small_energy (F : Matrix B A ℝ) (t : ℝ) (Q : Matrix A C ℝ) :
    energy (small F t * Q) ≤ energy Q := by
  rw [← energy_left _ (rotate_left Fᵀ) (small F t * Q), small_left,
    ← energy_left _ (rotate_left Fᵀ) Q]
  unfold energy
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [diagonal_mul, keep]
  split <;> simp [sq_nonneg]

theorem energy_small (F : Matrix B A ℝ) (t : ℝ) (Q : Matrix C A ℝ) :
    energy (Q * small F t) ≤ energy Q := by
  rw [← energy_transpose, transpose_mul, small_symmetric, ← energy_transpose Q]
  exact small_energy _ _ _

theorem cut_energy (F : Matrix B A ℝ) (t : ℝ) (Q : Matrix A C ℝ) :
    energy (cut F t * Q) ≤ energy (F * Q) := by
  rw [cut, Matrix.mul_assoc, product_energy, product_energy, small_left]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (spectrum_nonneg Fᵀ i)
  rw [diagonal_mul, keep]
  split <;> simp [sq_nonneg]

theorem low_bound (F : Matrix B A ℝ) (t : ℝ) (Q : Matrix A C ℝ) :
    energy (cut F t * Q) ≤ t ^ 2 * energy Q := by
  rw [cut, Matrix.mul_assoc, product_energy, small_left, ← energy_left _ (rotate_left Fᵀ) Q]
  simp only [energy, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [diagonal_mul, keep]
  split
  · rename_i h
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · simp only [zero_mul, sq, mul_zero]
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem high_bound (F : Matrix B A ℝ) (t : ℝ) (Q : Matrix A C ℝ) :
    t ^ 2 * energy (Q - small F t * Q) ≤ energy (F * Q) := by
  rw [← energy_left _ (rotate_left Fᵀ), Matrix.mul_sub, small_left, product_energy]
  simp only [energy, Finset.mul_sum, Matrix.sub_apply]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [diagonal_mul, keep]
  split
  · simp only [one_mul, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_zero]
    exact mul_nonneg (spectrum_nonneg Fᵀ i) (sq_nonneg _)
  · rename_i h
    rw [zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg _)

/-- A low projection fixes every smaller cutoff. -/
theorem nested (F : Matrix B A ℝ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    small F u * small F t = small F u := by
  have hd : diagonal (fun i => keep u (spec F i)) * diagonal (fun i => keep t (spec F i)) =
      diagonal (fun i => keep u (spec F i)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h : spec F i ≤ u ^ 2
    · simp [keep, h, h.trans (pow_le_pow_left₀ hu hut 2)]
    · simp [keep, h]
  unfold small
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotate Fᵀ) (rotate Fᵀ)ᵀ, rotate_right, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _), hd]

theorem cut_nested (F : Matrix B A ℝ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    cut F u * small F t = cut F u := by
  rw [cut, Matrix.mul_assoc, nested F hu hut]

theorem cut_zero (F : Matrix B A ℝ) (t : ℝ)
    (hz : ∀ i, spec F i ≤ t ^ 2 → spec F i = 0) : cut F t = 0 := by
  have he : energy (cut F t * (1 : Matrix A A ℝ)) = 0 := by
    rw [cut, Matrix.mul_assoc, product_energy, small_left]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    rw [diagonal_mul, keep]
    split
    · rename_i h
      rw [hz i h, zero_mul]
    · simp
  rw [Matrix.mul_one] at he
  ext i j
  have h : (cut F t i j) ^ 2 ≤ energy (cut F t) :=
    (single_le_sum (f := fun k => cut F t i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, cut F t k l ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  rw [Matrix.zero_apply]
  exact sq_eq_zero_iff.mp (le_antisymm (h.trans_eq he) (sq_nonneg _))

variable [DecidableEq B]

/-- The projections on the two ends of an edge commute through its kernel.
When two eigenvalues differ the corresponding matrix entry must vanish. -/
theorem intertwine (F : Matrix B A ℝ) (t : ℝ) :
    small Fᵀ t * F = F * small F t := by
  let L := rotate F
  let R := rotate Fᵀ
  let W := L * F * Rᵀ
  let d := spectrumOf F
  let e := spec F
  have h₁ : diagonal d * L = L * (F * Fᵀ) := by
    simpa only [transpose_transpose, spec, d, L] using (right_gram Fᵀ).symm
  have h₂ : Rᵀ * diagonal e = Fᵀ * F * Rᵀ := by
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, R, e]
      using congrArg Matrix.transpose (right_gram F).symm
  have hw : diagonal d * W = W * diagonal e := by
    unfold W
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc (L * F) Rᵀ, h₂]
    simp only [Matrix.mul_assoc]
  have hw' : diagonal (fun i => keep t (d i)) * W = W * diagonal (fun j => keep t (e j)) := by
    ext i j
    have hij := congrArg (fun M : Matrix B A ℝ => M i j) hw
    simp only [diagonal_mul, mul_diagonal] at hij ⊢
    by_cases hz : W i j = 0
    · simp [hz]
    · have hde : d i = e j := mul_right_cancel₀ hz (hij.trans (mul_comm _ _))
      rw [hde, mul_comm]
  have hh := congrArg (fun M : Matrix B A ℝ => Lᵀ * M * R) hw'
  have hl : Lᵀ * L = 1 := rotate_left F
  have hr : Rᵀ * R = 1 := rotate_left Fᵀ
  change Lᵀ * (_ * W) * R = Lᵀ * (W * _) * R at hh
  unfold W at hh
  rw [Matrix.mul_assoc Lᵀ, Matrix.mul_assoc _ (L * F * Rᵀ) R, Matrix.mul_assoc (L * F) Rᵀ,
    hr, Matrix.mul_one, ← Matrix.mul_assoc Lᵀ (L * F * Rᵀ), ← Matrix.mul_assoc Lᵀ (L * F),
    ← Matrix.mul_assoc Lᵀ L, hl, Matrix.one_mul] at hh
  simp only [small, spec, transpose_transpose, Matrix.mul_assoc]
  simpa only [L, R, d, e, spec, Matrix.mul_assoc] using hh

theorem cut_transpose (F : Matrix B A ℝ) (t : ℝ) :
    (cut F t)ᵀ = cut Fᵀ t := by
  rw [cut, transpose_mul, small_symmetric, cut]
  simpa only [transpose_transpose] using intertwine Fᵀ t

end Entangled.Modes
