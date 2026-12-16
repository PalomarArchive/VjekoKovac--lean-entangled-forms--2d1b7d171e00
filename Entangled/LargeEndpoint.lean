module

public import Entangled.LargeComplement

/-!
# Endpoint estimate for a truncated triangle

For a high projection at one edge and a low projection at another, the
singular-coordinate estimate (3.3) can be applied directly to blocks of (3.2).
Projecting first avoids division by individual singular values and choosing
a measurable basis. The two outside groups can be correlated through the
weight w. Their cell masses are incorporated into U and V by square roots.
-/

open Matrix Finset
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C I H G : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype H] [Fintype G]

def col (T : Matrix A (G × B) ℝ) (k : G) : Matrix A B ℝ :=
  Matrix.of fun i j => T i (k,j)

def block (Z : Matrix (H × C) (G × B) ℝ) (h : H) (k : G) : Matrix C B ℝ :=
  Matrix.of fun i j => Z (h,i) (k,j)

theorem col_energy (T : Matrix A (G × B) ℝ) :
    ∑ k, energy (col T k) = energy T := (blocks_energy (col T)).symm

theorem block_energy (Z : Matrix (H × C) (G × B) ℝ) :
    ∑ h, ∑ k, energy (block Z h k) = energy Z := by
  simp only [energy, Fintype.sum_prod_type, block, of_apply]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]

/-- Row multiplication, with no restriction on the direction. -/
theorem diag_energy [DecidableEq A] (u : A → ℝ) (T : Matrix A B ℝ) {m : ℝ}
    (hu : ∀ i, u i ^ 2 ≤ m) :
    energy (diagonal u * T) ≤ m * energy T := by
  simp only [energy, diagonal_mul, mul_pow, Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

theorem add_estimate (X Y : Matrix A B ℝ) :
    energy (X + Y) ≤ 2 * (energy X + energy Y) := by
  simp only [energy, Matrix.add_apply, ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (X i j - Y i j)]

/-- Complement of the low projection, applied to all columns. -/
def high [DecidableEq A] (F : Matrix C A ℝ) (t : ℝ) (Q : Matrix A B ℝ) :=
  Q - small F t * Q

theorem high_energy [DecidableEq A] (F : Matrix C A ℝ) (t : ℝ) (Q : Matrix A B ℝ) :
    energy (high F t Q) ≤ energy Q := by
  rw [high, ← energy_left _ (rotate_left Fᵀ), Matrix.mul_sub, small_left,
    ← energy_left _ (rotate_left Fᵀ) Q]
  unfold energy
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [Matrix.sub_apply, diagonal_mul, keep]
  split <;> simp [sq_nonneg]

omit [Fintype G] [Fintype H] [Fintype B] [Fintype C] in
theorem block_mul (X : Matrix A (H × C) ℝ) (Y : Matrix A (G × B) ℝ) (h : H) (k : G) :
    block (Xᵀ * Y) h k = (col X h)ᵀ * col Y k := by
  ext i j
  rfl

variable [DecidableEq A]

omit [Fintype G] [Fintype B] in
theorem col_attach (F : Matrix A B ℝ) (U : G → A → ℝ) (k : G) :
    col (attach U F) k = diagonal (U k) * F := by
  ext i j
  rw [diagonal_mul]
  rfl

omit [Fintype G] [Fintype H] [Fintype B] [Fintype C] in
/-- Extract a fixed pair of outside cells from the decomposition (3.2). -/
theorem block_split (F : Matrix A C ℝ) (J : Matrix A B ℝ) (D : Matrix A A ℝ)
    (U : H → A → ℝ) (V : G → A → ℝ)
    (T : Matrix A (G × B) ℝ) (R : Matrix A (H × C) ℝ) (Z : Matrix (H × C) (G × B) ℝ)
    {δ : ℝ}
    (he : (attach U F)ᵀ * D * attach V J = (attach U F)ᵀ * T +
       Rᵀ * attach V J + Real.sqrt δ • Z) (h : H) (k : G) :
    Fᵀ * (diagonal (U h) * D * diagonal (V k)) * J =
      Fᵀ * (diagonal (U h) * col T k) +
      (diagonal (V k) * col R h)ᵀ * J + Real.sqrt δ • block Z h k := by
  have hh := congrArg (fun M => block M h k) he
  have hc : col (D * attach V J) k = D * col (attach V J) k := by
    ext i j
    rfl
  rw [Matrix.mul_assoc, block_mul, hc, col_attach, col_attach] at hh
  have hr : block ((attach U F)ᵀ * T + Rᵀ * attach V J + Real.sqrt δ • Z) h k =
      block ((attach U F)ᵀ * T) h k + block (Rᵀ * attach V J) h k +
      Real.sqrt δ • block Z h k := by
    ext i j
    rfl
  rw [hr, block_mul, block_mul, col_attach, col_attach] at hh
  simpa only [transpose_mul, diagonal_transpose, Matrix.mul_assoc] using hh

variable [DecidableEq B]

/-- The endpoint estimate for a single pair of outside cells. The edge F
is viewed from the common vertex, and J is the other edge in that orientation. -/
theorem high_low_cell {δ K t l : ℝ} (hd : 0 < δ) (hk : 0 < K) (ht : 0 < t)
    (hkδ : K * δ ≤ l ^ 2) (hl : l ^ 2 ≤ 4 * t ^ 2)
    (F : Matrix A C ℝ) (J : Matrix A B ℝ) (D : Matrix A A ℝ)
    (T : Matrix A B ℝ) (R : Matrix A C ℝ) (Z : Matrix C B ℝ)
    (he : Fᵀ * D * J = Fᵀ * T + Rᵀ * J + Real.sqrt δ • Z) :
    energy (high Fᵀ t (D * cut J l)) ≤
      2 * energy T + 16 * energy R + 16 * K⁻¹ * energy Z := by
  let T' := T * small J l
  let W := D * cut J l - T'
  have he' : Fᵀ * W = Rᵀ * cut J l + Real.sqrt δ • (Z * small J l) := by
    unfold W T' cut
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc Fᵀ T,
      Matrix.mul_assoc Rᵀ J, add_assoc, add_sub_cancel_left]
  have hR : energy (Rᵀ * cut J l) ≤ l ^ 2 * energy R := by
    rw [← energy_transpose, transpose_mul, transpose_transpose, cut_transpose]
    exact low_bound _ _ _
  have hW : energy (high Fᵀ t W) ≤ 8 * energy R + 8 * K⁻¹ * energy Z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    apply (high_bound _ _ _).trans
    rw [he']
    apply (add_estimate _ _).trans
    rw [energy_smul, Real.sq_sqrt hd.le]
    have hZ := mul_le_mul_of_nonneg_left (energy_small J l Z) hd.le
    have hδ : δ ≤ K⁻¹ * (4 * t ^ 2) := (le_inv_mul_iff₀ hk).mpr (hkδ.trans hl)
    linarith only [hR, hZ, mul_le_mul_of_nonneg_right hl (energy_nonneg R),
      mul_le_mul_of_nonneg_right hδ (energy_nonneg Z)]
  have heh : high Fᵀ t (D * cut J l) = high Fᵀ t W + high Fᵀ t T' := by
    rw [show D * cut J l = W + T' from (sub_add_cancel _ _).symm]
    simp only [high, Matrix.mul_add]
    abel
  rw [heh]
  apply (add_estimate _ _).trans
  have hT := (high_energy Fᵀ t T').trans (energy_small J l T)
  linarith only [hW,hT]

/-- Weights with two bounded marginals. The zero masses require no special
convention because no division by a cell mass occurs. -/
structure Marginals (μ : H → ℝ) (ν : G → ℝ) (w : H → G → ℝ) (K M : ℝ) : Prop where
  pos : 0 < K
  one : 1 ≤ M
  left : ∀ h, 0 ≤ μ h
  right : ∀ k, 0 ≤ ν k
  nonneg : ∀ h k, 0 ≤ w h k
  upper : ∀ h k, w h k ≤ K
  col : ∀ k, ∑ h, μ h * w h k ≤ M
  row : ∀ h, ∑ k, ν k * w h k ≤ M

omit [DecidableEq A] [DecidableEq B] in
theorem sum_split {K M : ℝ} {μ : H → ℝ} {ν : G → ℝ} {w : H → G → ℝ}
    (hw : Marginals μ ν w K M) (X : H → G → ℝ)
    (T : Matrix A (G × B) ℝ) (R : Matrix A (H × C) ℝ) (Z : Matrix (H × C) (G × B) ℝ)
    (hb : ∀ h k, X h k ≤ 2 * (μ h * energy (col T k)) +
      16 * (ν k * energy (col R h)) + 16 * K⁻¹ * energy (block Z h k)) :
    (∑ h, ∑ k, w h k * X h k) ≤ 16 * M * (energy T + energy R + energy Z) := by
  have hT : (∑ h, ∑ k, w h k * (μ h * energy (col T k))) ≤ M * energy T := by
    rw [sum_comm, ← col_energy T, Finset.mul_sum]
    apply sum_le_sum
    intro k _
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw.col k) (energy_nonneg _))
    rw [Finset.sum_mul]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  have hR : (∑ h, ∑ k, w h k * (ν k * energy (col R h))) ≤ M * energy R := by
    rw [← col_energy R, Finset.mul_sum]
    apply sum_le_sum
    intro h _
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw.row h) (energy_nonneg _))
    rw [Finset.sum_mul]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  have hZ : (∑ h, ∑ k, w h k * (K⁻¹ * energy (block Z h k))) ≤ M * energy Z := by
    rw [← block_energy Z, Finset.mul_sum]
    apply sum_le_sum
    intro h _
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_inv_le_one_of_le₀ (hw.upper h k) hw.pos.le).trans
      hw.one) (energy_nonneg _)
  rw [mul_add, mul_add, mul_assoc 16, mul_assoc 16, mul_assoc 16]
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 16))
    (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 16)))
    (mul_le_mul_of_nonneg_left hZ (by norm_num : (0:ℝ) ≤ 16)))
  simp only [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro k _
  have hx := mul_le_mul_of_nonneg_left (hb h k) (hw.nonneg h k)
  linarith only [hx, mul_nonneg (hw.nonneg h k) (mul_nonneg (hw.left h) (energy_nonneg (col T k)))]

/-- At a selected vertex, two outside factors and the fixed row multiplier
give the multiplier at a pair of outside cells. U and W incorporate square
roots of masses, whereas D' is the unnormalized multiplier at that cell. -/
structure Star (μ : H → ℝ) (ν : G → ℝ) (D' : H → G → Matrix A A ℝ) where
  U : H → A → ℝ
  W : G → A → ℝ
  D : Matrix A A ℝ
  symm : Dᵀ = D
  first : ∀ h i, U h i ^ 2 ≤ μ h
  second : ∀ k i, W k i ^ 2 ≤ ν k
  join : ∀ h k, diagonal (U h) * D * diagonal (W k) =
    (Real.sqrt (μ h) * Real.sqrt (ν k)) • D' h k

variable [DecidableEq C] [DecidableEq G] [DecidableEq H]
  {K M : ℝ} {μ : H → ℝ} {ν : G → ℝ} {w : H → G → ℝ}
  {D' : H → G → Matrix A A ℝ}

/-- The Hessian uses the original full matrices throughout the projection. -/
def Star.cost (S : Star μ ν D') (δ : ℝ) (F : Matrix A C ℝ) (J : Matrix A B ℝ) :=
  rowHessian δ (fromCols (attach S.U F) (attach S.W J)) S.D

/-- An endpoint of a triangle with the large modes of F opposite the small
modes of J. The singular values of J that survive are at most twice the
threshold of F. The bound is uniform in the number of cells. -/
theorem endpoint_weighted {δ t l : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hkδ : K * δ ≤ l ^ 2) (hl : l ^ 2 ≤ 4 * t ^ 2)
    (hw : Marginals μ ν w K M) (S : Star μ ν D') (F : Matrix A C ℝ) (J : Matrix A B ℝ) :
    (∑ h, ∑ k, w h k * (μ h * ν k * energy (high Fᵀ t (D' h k * cut J l)))) ≤
      64 * M * S.cost δ F J := by
  obtain ⟨T,R,Z,he,hb⟩ := off_diagonal_split hd (attach S.U F) (attach S.W J) S.D S.symm
  have hM : 0 ≤ M := zero_le_one.trans hw.one
  apply le_trans (sum_split hw _ T R Z ?_)
  · apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hM)).trans_eq
    unfold Star.cost
    ring
  intro h k
  have hh := high_low_cell hd hw.pos ht hkδ hl F J _ _ _ _
    (block_split F J S.D S.U S.W T R Z he h k)
  rw [S.join, Matrix.smul_mul] at hh
  have hsm (a : ℝ) (X : Matrix A B ℝ) :
      high Fᵀ t (a • X) = a • high Fᵀ t X := by
    rw [high, high, Matrix.mul_smul, smul_sub]
  rw [hsm, energy_smul, mul_pow, Real.sq_sqrt (hw.left h), Real.sq_sqrt (hw.right k)] at hh
  apply hh.trans
  have hu := diag_energy (S.U h) (col T k) (S.first h)
  have hv := diag_energy (S.W k) (col R h) (S.second k)
  linarith only [hu,hv]

end Entangled.Modes
