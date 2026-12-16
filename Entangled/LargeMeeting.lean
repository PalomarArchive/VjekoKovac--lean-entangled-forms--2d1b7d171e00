module

public import Entangled.LargeSum

/-!
# The two positions of the distinguished edge

The outside index here is the tuple of all other vertices, with its product
measure m. When the third triangle edge Z is distinguished, take w = 1.
When the distinguished edge meets only vertex A, its modulus belongs to w,
and its actual value occurs in the diagonal multiplier X. The estimates use
the original unprojected star integrals and a row Hessian at vertex B.
-/

open Matrix Finset
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C I H G : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype H] [Fintype G]

theorem adjoint_form (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ) :
    form F J Z X Y W = pair (Fᵀ * Y * J) (X * Z * Wᵀ) := by
  rw [form, pair_symmetric, pair_right, Matrix.mul_assoc F, Matrix.mul_assoc F,
    Matrix.mul_assoc Fᵀ, pair_left Fᵀ, transpose_transpose]

theorem pair_blocks (Q R : H → Matrix A C ℝ) :
    pair (blocks Q) (blocks R) = ∑ h, pair (Q h) (R h) := by
  simp only [pair, Fintype.sum_prod_type, blocks_apply]
  rw [sum_comm]

variable [DecidableEq B]

def joint (m r : H → ℝ) (X : H → Matrix A A ℝ) (U : H → B → ℝ)
    (W : H → Matrix C C ℝ) (D : Matrix B B ℝ)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ) :=
  ∑ h, r h * (m h * form F J Z (X h) (D * diagonal (U h)) (W h))

def test (m r : H → ℝ) (X : H → Matrix A A ℝ) (W : H → Matrix C C ℝ)
    (Z : Matrix A C ℝ) (h : H) :=
  (r h * Real.sqrt (m h)) • (X h * Z * (W h)ᵀ)

def lifted (m : H → ℝ) (U : H → B → ℝ) (h : H) (i : B) :=
  Real.sqrt (m h) * U h i

theorem joint_pair (m r : H → ℝ) (hm : ∀ h, 0 ≤ m h) (X : H → Matrix A A ℝ)
    (U : H → B → ℝ) (W : H → Matrix C C ℝ) (D : Matrix B B ℝ)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ) :
    joint m r X U W D F J Z = localPair F J D (test m r X W Z) (lifted m U) := by
  have he : attach (lifted m U) J = blocks (fun h => Real.sqrt (m h) • (diagonal (U h) * J)) := by
    ext i ⟨h,j⟩
    simp only [attach, blocks_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul, of_apply, lifted,
      mul_assoc]
  rw [joint, localPair, he, blocks_mul, pair_blocks]
  apply sum_congr rfl
  intro h _
  rw [adjoint_form, test, Matrix.mul_smul, pair_smul, pair_symmetric _ (_ • _), pair_smul,
    pair_symmetric (X h * _ * _)]
  simp only [Matrix.mul_assoc]
  rw [show ∀ z : ℝ, Real.sqrt (m h) * (r h * Real.sqrt (m h) * z) =
          r h * (m h * z) from fun z => by
            rw [show Real.sqrt (m h) * (r h * Real.sqrt (m h) * z) = r h * (Real.sqrt (m h) ^ 2 * z) by ring, Real.sq_sqrt (hm h)]]

/-- The two original squares from integrating over A and C respectively. -/
def starA (m : H → ℝ) (X : H → Matrix A A ℝ)
    (F : Matrix B A ℝ) (Z : Matrix A C ℝ) :=
  ∑ h, m h * energy (F * X h * Z)

def starC (m : H → ℝ) (w : H → A → ℝ) (W : H → Matrix C C ℝ)
    (J : Matrix B C ℝ) (Z : Matrix A C ℝ) :=
  ∑ h, m h * ∑ i, w h i * ∑ j, (Z * (W h)ᵀ * Jᵀ) i j ^ 2

omit [DecidableEq B] in
theorem source_bound [DecidableEq C] (m r : H → ℝ) (hm : ∀ h, 0 ≤ m h)
    (hr : ∀ h, r h ^ 2 ≤ 1) (X : H → Matrix A A ℝ) (W : H → Matrix C C ℝ)
    (F : Matrix B A ℝ) (Z : Matrix A C ℝ) {M : ℝ} (hw : ∀ h, Mask (W h) M) :
    source F (test m r X W Z) ≤ M * starA m X F Z := by
  rw [source, starA, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  rw [test, Matrix.mul_smul, energy_smul, mul_pow, Real.sq_sqrt (hm h),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have he := (hw h).bound (F * X h * Z)ᵀ
  rw [← energy_transpose ((W h) * _), transpose_mul, transpose_transpose,
    energy_transpose (F * X h * Z)] at he
  apply (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (hm h) (hr h)) (energy_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_left he (hm h)).trans_eq (by ring)

variable [DecidableEq A]

/-- The exceptional factor may be arbitrarily large, bounded by the
weight times a fixed constant. The same definition covers the unit weight. -/
def WeightedMask (X : Matrix A A ℝ) (w : A → ℝ) (M : ℝ) : Prop :=
  ∃ x : A → ℝ, X = diagonal x ∧ ∀ i, x i ^ 2 ≤ M * w i ^ 2

omit [Fintype H] in
theorem weighted_vanishes (m r : H → ℝ)
    (X : H → Matrix A A ℝ) (W : H → Matrix C C ℝ) (Z : Matrix A C ℝ)
    (w : H → A → ℝ) {M : ℝ} (hx : ∀ h, WeightedMask (X h) (w h) M) :
    Vanishes (test m r X W Z) w := by
  intro h i hw j
  obtain ⟨x,he,hb⟩ := hx h
  have hz : x i = 0 := by
    have hh := hb i
    rw [hw, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  rw [test, he, Matrix.mul_assoc, Matrix.smul_apply, diagonal_mul, hz, zero_mul, smul_zero]

omit [DecidableEq B] in
theorem compensated_bound (m r : H → ℝ) (hm : ∀ h, 0 ≤ m h)
    (hr : ∀ h, r h ^ 2 ≤ 1) (X : H → Matrix A A ℝ) (W : H → Matrix C C ℝ)
    (J : Matrix B C ℝ) (Z : Matrix A C ℝ) (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i)
    {M : ℝ} (hx : ∀ h, WeightedMask (X h) (w h) M) :
    weighted J (test m r X W Z) w ≤ M * starC m w W J Z := by
  rw [weighted, starC, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  obtain ⟨x,he,hb⟩ := hx h
  rw [test, he, Matrix.smul_mul, Matrix.mul_assoc (diagonal x),
    Matrix.mul_assoc (diagonal x)]
  simp only [Finset.mul_sum, Finset.sum_div, Matrix.smul_apply, smul_eq_mul, diagonal_mul,
    mul_pow, Real.sq_sqrt (hm h)]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases (hw h i).eq_or_lt with h₀|h₀
  · simp [← h₀]
  · rw [div_le_iff₀ h₀]
    have h₁ := mul_le_of_le_one_left (hm h) (hr h)
    exact (mul_le_mul h₁
      (mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hm h)).trans_eq (by ring)

/-- Original form minus the form with both ordinary edges cut at t.
The quantities starA and starC are evaluated on the *original* edge data.
The direction D acts on the common row B of the two ordinary edges. -/
theorem meeting [DecidableEq C] [DecidableEq H] {δ t K M : ℝ} (hd : 0 < δ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hδ : K * δ ≤ t ^ 2)
    (m r : H → ℝ) (hm : ∀ h, 0 ≤ m h) (hr : ∀ h, r h ^ 2 ≤ 1)
    (X : H → Matrix A A ℝ) (U : H → B → ℝ) (W : H → Matrix C C ℝ)
    (D : Matrix B B ℝ) (hs : Dᵀ = D) (F : Matrix B A ℝ) (J : Matrix B C ℝ)
    (Z : Matrix A C ℝ) (w : H → A → ℝ)
    (hw : ∀ h i, 0 ≤ w h i) (hu : ∀ h i, w h i ≤ K)
    (hx : ∀ h, WeightedMask (X h) (w h) M) (hz : ∀ h, Mask (W h) M)
    (hU : ∀ i j, ∑ h, w h i * (m h * U h j ^ 2) ≤ M) :
    2 * |joint m r X U W D F J Z - joint m r X U W D (cut F t) (cut J t) Z| ≤
      4 * rowHessian δ (fromCols F (attach (lifted m U) J)) D +
      6 * M * starA m X F Z + (4 * M + 2) * M * starC m w W J Z := by
  have hU' (i j) : ∑ h, w h i * lifted m U h j ^ 2 ≤ M := by
    simpa only [lifted, mul_pow, Real.sq_sqrt (hm _)] using hU i j
  rw [joint_pair m r hm, joint_pair m r hm]
  apply (complement hd hK hδ F J D hs _ _ w hw hu
    (weighted_vanishes m r X W Z w hx) hM hU').trans
  have h₁ := source_bound m r hm hr X W F Z hz
  have h₂ := compensated_bound m r hm hr X W J Z w hw hx
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * M + 2 by positivity)]

end Entangled.Modes
