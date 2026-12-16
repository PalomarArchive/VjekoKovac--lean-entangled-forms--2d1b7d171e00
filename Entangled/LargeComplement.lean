module

public import Entangled.LargeProjection

/-!
# A triangle with one of its two ordinary edges above the threshold

Section 3.4 of V. Kovač, *Entangled singular integral forms associated
with undirected graphs*. The functions below absorb the square root of
each outside cell mass into both U and Q. In particular, the hypothesis
on U is a weighted bound on the outside integral for each fixed input pair.

The proof treats the distinguished kernel on the third edge and on an
outside edge at a single triangle vertex. The former uses the unit weight.
For the latter, the weight can vanish. Its zero rows must also vanish in Q.
-/

open Matrix Finset
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C I H : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype H]

/-- Matrix formed by concatenating a finite family of blocks. -/
def blocks (Q : H → Matrix A C ℝ) : Matrix A (H × C) ℝ :=
  Matrix.of fun i j => Q j.1 i j.2

omit [Fintype A] [Fintype C] [Fintype H] in
theorem blocks_apply (Q : H → Matrix A C ℝ) (i : A) (h : H) (j : C) :
    blocks Q i (h,j) = Q h i j := rfl

theorem blocks_energy (Q : H → Matrix A C ℝ) :
    energy (blocks Q) = ∑ h, energy (Q h) := by
  simp only [energy, Fintype.sum_prod_type, blocks_apply]
  rw [sum_comm]

omit [Fintype H] [Fintype B] [Fintype C] in
theorem blocks_mul (F : Matrix B A ℝ) (Q : H → Matrix A C ℝ) :
    F * blocks Q = blocks (fun h => F * Q h) := by
  ext i ⟨h,j⟩
  rfl

omit [Fintype H] [Fintype A] [Fintype C] in
theorem blocks_sub (Q R : H → Matrix A C ℝ) :
    blocks (fun h => Q h - R h) = blocks Q - blocks R := by
  ext i ⟨h,j⟩
  rfl

/-- Block columns Y(b,c,h) = B(b,c) U(b,h). -/
def attach (U : H → B → ℝ) (G : Matrix B C ℝ) : Matrix B (H × C) ℝ :=
  blocks fun h => Matrix.of fun i j => U h i * G i j

omit [Fintype A] [Fintype B] in
theorem blocks_attach (Q : H → Matrix A C ℝ) (U : H → B → ℝ) (G : Matrix B C ℝ)
    (i : A) (j : B) :
    (blocks Q * (attach U G)ᵀ) i j = ∑ h, U h j * (Q h * Gᵀ) i j := by
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, attach,
    blocks_apply, of_apply, Finset.mul_sum, mul_left_comm]

/-- The two sums of squares in §3.4, before and after compensation by the
weight of the distinguished outside edge. -/
def source (F : Matrix B A ℝ) (Q : H → Matrix A C ℝ) :=
  ∑ h, energy (F * Q h)

def weighted (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ) (w : H → A → ℝ) :=
  ∑ h, ∑ i, (∑ j, (Q h * Gᵀ) i j ^ 2) / w h i

def Vanishes (Q : H → Matrix A C ℝ) (w : H → A → ℝ) : Prop :=
  ∀ h i, w h i = 0 → ∀ j, Q h i j = 0

omit [Fintype A] [Fintype H] [Fintype B] in
theorem row_zero {Q : H → Matrix A C ℝ} {w : H → A → ℝ}
    (hz : Vanishes Q w) (G : Matrix B C ℝ) (h : H) (i : A) (hw : w h i = 0) (j : B) :
    (Q h * Gᵀ) i j = 0 := by
  simp only [Matrix.mul_apply, hz h i hw, zero_mul, sum_const_zero]

theorem weighted_nonneg (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ)
    (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i) : 0 ≤ weighted G Q w :=
  sum_nonneg fun h _ => sum_nonneg fun i _ =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hw h i)

theorem weighted_unwrap (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ)
    (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i)
    (hz : Vanishes Q w) {K : ℝ} (hu : ∀ h i, w h i ≤ K) :
    (∑ h, energy (Q h * Gᵀ)) ≤ K * weighted G Q w := by
  simp only [energy, weighted, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro i _
  rcases (hw h i).eq_or_lt with h0|h0
  · simp [row_zero hz G h i h0.symm, h0.symm]
  · rw [← mul_div_assoc, le_div_iff₀ h0, mul_comm _ (w h i)]
    exact mul_le_mul_of_nonneg_right (hu h i) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Cauchy–Schwarz in the outside variables with the zero-row convention. -/
theorem weighted_contract (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ) (U : H → B → ℝ)
    (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i) (hz : Vanishes Q w)
    {M : ℝ} (hU : ∀ i j, ∑ h, w h i * U h j ^ 2 ≤ M) :
    energy (blocks Q * (attach U G)ᵀ) ≤ M * weighted G Q w := by
  unfold energy weighted
  simp only [blocks_attach, Finset.sum_div]
  conv_rhs => rhs; rw [sum_comm]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  conv_rhs => rhs; rw [sum_comm]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_right (hU i j)
    (sum_nonneg fun h _ => div_nonneg (sq_nonneg _) (hw h i)))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun h _ => mul_nonneg (hw h i) (sq_nonneg _))
    (fun h _ => div_nonneg (sq_nonneg _) (hw h i))
  intro h _
  by_cases h0 : w h i = 0
  · simp [h0, row_zero hz G h i h0]
  · exact le_of_eq (by field_simp)

variable [DecidableEq C]

/-- The weight depends on the row, so contraction in the other coordinate
remains valid. A single-column matrix isolates the required row. -/
theorem weighted_cut (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ)
    (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i) (t : ℝ) :
    weighted (cut G t) Q w ≤ weighted G Q w := by
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (hw h i)
  let W : Matrix C Unit ℝ := Matrix.of fun j _ => Q h i j
  have he (R : Matrix B C ℝ) :
      energy (R * W) = ∑ j, (Q h * Rᵀ) i j ^ 2 := by
    simp [W, energy, Matrix.mul_apply, mul_comm]
  simpa only [he] using cut_energy G t W

omit [Fintype A] in
theorem blocks_cut (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ) (U : H → B → ℝ) (t : ℝ) :
    blocks (fun h => Q h * small G t) * (attach U G)ᵀ =
      blocks Q * (attach U (cut G t))ᵀ := by
  ext i j
  simp only [blocks_attach, cut, transpose_mul, small_symmetric, Matrix.mul_assoc]

variable [DecidableEq A]

/-- The part paired with the large modes of at least one of the two edges. -/
def outside (F : Matrix B A ℝ) (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ) (t : ℝ) :=
  blocks fun h => Q h - small F t * Q h * small G t

omit [Fintype H] in
theorem outside_eq (F : Matrix B A ℝ) (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ) (t : ℝ) :
    outside F G Q t = blocks Q - small F t * blocks (fun h => Q h * small G t) := by
  rw [outside, blocks_mul, ← blocks_sub]
  simp only [Matrix.mul_assoc]

theorem outside_source (F : Matrix B A ℝ) (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ)
    (t : ℝ) : energy (F * outside F G Q t) ≤ 4 * source F Q := by
  rw [outside, blocks_mul, blocks_energy, source, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply (sub_estimate _ _).trans
  have hh := (energy_small G t (cut F t * Q h)).trans (cut_energy F t (Q h))
  unfold cut at hh
  linarith only [hh]

theorem outside_weighted (F : Matrix B A ℝ) (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ)
    (U : H → B → ℝ) (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i) (hz : Vanishes Q w)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ i j, ∑ h, w h i * U h j ^ 2 ≤ M) (t : ℝ) :
    energy (outside F G Q t * (attach U G)ᵀ) ≤ 4 * M * weighted G Q w := by
  rw [outside_eq, Matrix.sub_mul, Matrix.mul_assoc, blocks_cut]
  apply (sub_estimate _ _).trans
  have h₁ := weighted_contract G Q U w hw hz hU
  have h₂ := (small_energy F t _).trans ((weighted_contract (cut G t) Q U w hw hz hU).trans
    (mul_le_mul_of_nonneg_left (weighted_cut G Q w hw t) hM))
  linarith only [h₁,h₂]

theorem outside_error (F : Matrix B A ℝ) (G : Matrix B C ℝ) (Q : H → Matrix A C ℝ)
    (t : ℝ) :
    t ^ 2 * energy (outside F G Q t) ≤ 2 * (source F Q + ∑ h, energy (Q h * Gᵀ)) := by
  rw [outside, blocks_energy, source, ← sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  have he : Q h - small F t * Q h * small G t =
      (Q h - small F t * Q h) - small F t * (Q h * small G t - Q h) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, sub_sub_sub_cancel_right]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (sub_estimate _ _) (sq_nonneg t)).trans
  have h₁ := high_bound F t (Q h)
  have h₂ := mul_le_mul_of_nonneg_left (small_energy F t (Q h * small G t - Q h)) (sq_nonneg t)
  have h₃ := high_bound G t (Q h)ᵀ
  have hr : energy (Q h * small G t - Q h) = energy ((Q h)ᵀ - small G t * (Q h)ᵀ) := by
    rw [← energy_transpose, transpose_sub, transpose_mul, small_symmetric]
    unfold energy
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [Matrix.sub_apply, Matrix.sub_apply, sub_sq_comm]
  rw [hr] at h₂
  rw [← energy_transpose (Q h * Gᵀ), transpose_mul, transpose_transpose]
  linarith only [h₁,h₂,h₃]

/-- Original local pairing, with Q already incorporating the third edge and
the two endpoint multipliers. -/
def localPair (F : Matrix B A ℝ) (G : Matrix B C ℝ) (D : Matrix B B ℝ)
    (Q : H → Matrix A C ℝ) (U : H → B → ℝ) :=
  pair (Fᵀ * D * attach U G) (blocks Q)

/-- Moving the two low projections to the test kernel Q leaves precisely
the complementary part used in §3.4. -/
theorem complement_eq (F : Matrix B A ℝ) (G : Matrix B C ℝ) (D : Matrix B B ℝ)
    (Q : H → Matrix A C ℝ) (U : H → B → ℝ) (t : ℝ) :
    localPair F G D Q U - localPair (cut F t) (cut G t) D Q U =
      pair (Fᵀ * D * attach U G) (outside F G Q t) := by
  rw [localPair, localPair, outside_eq, pair_symmetric _ (_ - _), pair_sub,
    pair_symmetric (blocks Q), pair_symmetric (small F t * _)]
  congr 1
  rw [cut, transpose_mul, small_symmetric, Matrix.mul_assoc, Matrix.mul_assoc,
    pair_left, small_symmetric, ← Matrix.mul_assoc Fᵀ D, pair_right, pair_right _ (attach U G), Matrix.mul_assoc (small F t), ← blocks_cut, Matrix.mul_assoc]

omit [DecidableEq C] in
theorem split_pair [DecidableEq I] {δ : ℝ} (hd : 0 < δ)
    (X : Matrix B A ℝ) (Y : Matrix B I ℝ) (D : Matrix B B ℝ) (hs : Dᵀ = D)
    (Z : Matrix A I ℝ) :
    2 * |pair (Xᵀ * D * Y) Z| ≤ 4 * rowHessian δ (fromCols X Y) D +
      energy (X * Z) + energy (Z * Yᵀ) + δ * energy Z := by
  obtain ⟨T,R,E,he,hb⟩ := off_diagonal_split hd X Y D hs
  rw [he, pair_add, pair_add, pair_left Xᵀ, transpose_transpose, pair_right Rᵀ,
    pair_smul, pair_symmetric E Z, ← pair_smul (Real.sqrt δ) Z E]
  have hh := pair_estimate E (Real.sqrt δ • Z)
  rw [energy_smul, Real.sq_sqrt hd.le] at hh
  have hr := pair_estimate Rᵀ (Z * Yᵀ)
  rw [energy_transpose] at hr
  have ht := pair_estimate T (X * Z)
  rw [pair_symmetric _ E]
  have h₀ := abs_add_le (pair T (X * Z) + pair Rᵀ (Z * Yᵀ)) (pair E (Real.sqrt δ • Z))
  have h₁ := abs_add_le (pair T (X * Z)) (pair Rᵀ (Z * Yᵀ))
  linarith only [hb, ht, hr, hh, h₀, h₁]

/-- The complementary estimate uses a single row Hessian and the two
unprojected vertex energies. There is no positive power of K on the right. -/
theorem complement [DecidableEq H] {δ t K M : ℝ} (hd : 0 < δ) (hK : 1 ≤ K)
    (hd' : K * δ ≤ t ^ 2)
    (F : Matrix B A ℝ) (G : Matrix B C ℝ) (D : Matrix B B ℝ) (hs : Dᵀ = D)
    (Q : H → Matrix A C ℝ) (U : H → B → ℝ)
    (w : H → A → ℝ) (hw : ∀ h i, 0 ≤ w h i) (hu : ∀ h i, w h i ≤ K)
    (hz : Vanishes Q w) (hM : 0 ≤ M) (hU : ∀ i j, ∑ h, w h i * U h j ^ 2 ≤ M) :
    2 * |localPair F G D Q U - localPair (cut F t) (cut G t) D Q U| ≤
      4 * rowHessian δ (fromCols F (attach U G)) D +
      6 * source F Q + (4 * M + 2) * weighted G Q w := by
  rw [complement_eq]
  apply (split_pair hd F (attach U G) D hs _).trans
  have he : δ * energy (outside F G Q t) ≤ 2 * (source F Q + weighted G Q w) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hK)
    have h₀ : 0 ≤ source F Q := sum_nonneg fun _ _ => energy_nonneg _
    have h₁ := (mul_le_mul_of_nonneg_right hd' (energy_nonneg _)).trans (outside_error F G Q t)
    have h₂ := weighted_unwrap G Q w hw hz hu
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hK h₀]
  linarith only [he, outside_source F G Q t, outside_weighted F G Q U w hw hz hM hU t]

end Entangled.Modes
