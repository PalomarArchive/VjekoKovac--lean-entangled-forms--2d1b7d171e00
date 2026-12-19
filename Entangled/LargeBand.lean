module

public import Entangled.LargeEndpoint

/-!
# The small band and the exceptional third edge

A triangle is represented by its three real matrices in normalized cell
coordinates. Two spectral estimates isolate the terms of §§3.3 and 3.4.
The first gives the gain of one band width by the identity for the difference
of two spectral cutoffs. The second keeps the distinguished endpoint intact
in a square, allowing an unbounded multiplier at that vertex.
-/

open Matrix Finset
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C I H G : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype H] [Fintype G]

/-- Matrix contraction at a triangle. The two edges F and J share row B.
The third edge Z has row A and column C. -/
def form (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ) :=
  pair (F * X * Z) (Y * J * W)

theorem form_rotate (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ)
    (hx : Xᵀ = X) (hy : Yᵀ = Y) (hw : Wᵀ = W) :
    form F J Z X Y W = form Jᵀ Zᵀ F Y W X := by
  unfold form
  rw [pair_symmetric, pair_right, pair_left, ← pair_transpose J, pair_right _ F, pair_right _ Y]
  simp only [transpose_mul, hx, hy, hw, Matrix.mul_assoc]

theorem form_sub (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z Z' : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ) :
    form F J (Z - Z') X Y W = form F J Z X Y W - form F J Z' X Y W := by
  rw [form, form, form, Matrix.mul_sub, pair_sub]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Bounded real vertex multiplier in the basis of normalized cell indicators. -/
def Mask (D : Matrix A A ℝ) (M : ℝ) : Prop :=
  ∃ d : A → ℝ, D = diagonal d ∧ ∀ i, d i ^ 2 ≤ M

omit [Fintype A] in
theorem Mask.symm {D : Matrix A A ℝ} {M : ℝ} (hd : Mask D M) : Dᵀ = D := by
  obtain ⟨d,rfl,_⟩ := hd
  rw [diagonal_transpose]

omit [DecidableEq B] in
theorem Mask.bound {D : Matrix A A ℝ} {M : ℝ} (hd : Mask D M) (X : Matrix A B ℝ) :
    energy (D * X) ≤ M * energy X := by
  obtain ⟨d,rfl,h⟩ := hd
  exact diag_energy _ _ h

omit [DecidableEq B] in
theorem keep_left (Z : Matrix A C ℝ) {t l : ℝ} (ht : 0 ≤ t) (hl : t ≤ l) :
    small Zᵀ t * cut Z l = cut Z t := by
  rw [cut, ← Matrix.mul_assoc, intertwine]
  exact cut_nested Z ht hl

omit [DecidableEq A] [DecidableEq B] in
theorem keep_right (Z : Matrix A C ℝ) {t l : ℝ} (ht : 0 ≤ t) (hl : t ≤ l) :
    cut Z l * small Z t = cut Z t := by
  have he := congrArg Matrix.transpose (nested Z ht hl)
  rw [transpose_mul, small_symmetric, small_symmetric] at he
  rw [cut, Matrix.mul_assoc, he, cut]

omit [DecidableEq A] [DecidableEq B] in
theorem band_annihilates (Z : Matrix A C ℝ) {t l : ℝ} (ht : 0 ≤ t) (hl : t ≤ l) :
    (cut Z l - cut Z t) * small Z t = 0 := by
  rw [Matrix.sub_mul, keep_right Z ht hl, keep_right Z ht le_rfl, sub_self]

omit [DecidableEq A] [DecidableEq B] in
/-- Moving a high projection to the right endpoint inside a pairing. -/
theorem move_high (Q : Matrix B C ℝ) (Z : Matrix A C ℝ) (D : Matrix B B ℝ)
    (Y : Matrix C B ℝ) (t : ℝ) (hQ : Q * small Z t = 0) :
    pair Q (D * Yᵀ) = pair Q (D * (high Z t Y)ᵀ) := by
  rw [high, transpose_sub, transpose_mul, small_symmetric, Matrix.mul_sub,
    ← Matrix.mul_assoc, pair_symmetric Q (_ - _), pair_sub,
    pair_right (D * Yᵀ), small_symmetric, hQ, pair_symmetric Q]
  simp [pair]

omit [DecidableEq B] in
/-- The nonzero modes only see the high projections at the two endpoints. -/
theorem band_identity (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ)
    (hx : Xᵀ = X) (hw : Wᵀ = W) {t l : ℝ} (ht : 0 ≤ t) (hl : t ≤ l) :
    form F J (cut Z l - cut Z t) X Y W =
      pair ((high Zᵀ t (X * Fᵀ))ᵀ * cut Z l) (Y * (high Z t (W * Jᵀ))ᵀ) := by
  have h₁ : (high Zᵀ t (X * Fᵀ))ᵀ * cut Z l = F * X * (cut Z l - cut Z t) := by
    rw [high, transpose_sub, transpose_mul, transpose_mul, hx, transpose_transpose,
      small_symmetric, Matrix.sub_mul, Matrix.mul_assoc _ (small Zᵀ t), keep_left Z ht hl,
      Matrix.mul_sub, transpose_mul, hx, transpose_transpose]
  rw [h₁, ← move_high, transpose_mul, hw, transpose_transpose, ← Matrix.mul_assoc, form]
  rw [Matrix.mul_assoc, band_annihilates _ ht hl, Matrix.mul_zero]

/-- A direct estimate for the endpoint factors on one band. Endpoint factors are evaluated
with the original full high-edge projection. -/
theorem band_pointwise (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ)
    (hx : Xᵀ = X) (hw : Wᵀ = W) {M : ℝ} (hy : Mask Y M)
    {t l : ℝ} (ht : 0 ≤ t) (hl : t ≤ l) (hl' : 0 < l) :
    2 * |form F J (cut Z l - cut Z t) X Y W| ≤ l *
      (energy (high Zᵀ t (X * Fᵀ)) + M * energy (high Z t (W * Jᵀ))) := by
  rw [band_identity _ _ _ _ _ _ hx hw ht hl]
  let P := high Zᵀ t (X * Fᵀ)
  let R := high Z t (W * Jᵀ)
  have he := pair_estimate (l • (Y * Rᵀ)) (Pᵀ * cut Z l)
  rw [pair_smul, abs_mul, abs_of_pos hl', energy_smul, pair_symmetric] at he
  have h₀ : energy (Pᵀ * cut Z l) ≤ l ^ 2 * energy P := by
    rw [← energy_transpose, transpose_mul, transpose_transpose, cut_transpose]
    exact low_bound _ _ _
  have h₁ := hy.bound Rᵀ
  rw [energy_transpose] at h₁
  apply le_of_mul_le_mul_left _ hl'
  linarith only [he,h₀,mul_le_mul_of_nonneg_left h₁ (sq_nonneg l)]

/-- The second case in §3.4. The energy at the vertex A keeps the original
F and Z, and X need not be bounded. -/
theorem exceptional_pointwise (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (W : Matrix C C ℝ)
    (hw : Wᵀ = W) {M : ℝ} (hy : Mask Y M) (t : ℝ) :
    2 * |form (cut F t) J (Z - cut Z t) X Y W| ≤
      4 * energy (F * X * Z) + M * energy (high Z t (W * Jᵀ)) := by
  let Q := cut F t * X * (Z - cut Z t)
  have hz : Q * small Z t = 0 := by
    unfold Q
    rw [Matrix.mul_assoc, Matrix.sub_mul, show cut Z t = Z * small Z t from rfl, Matrix.mul_assoc Z, small_idempotent, sub_self,
      Matrix.mul_zero]
  have hQ : energy Q ≤ 4 * energy (F * X * Z) := by
    have hh := energy_small Z t (cut F t * X * Z)
    have h₀ := cut_energy F t (X * Z)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h₀
    unfold Q
    rw [Matrix.mul_sub, show cut Z t = Z * small Z t from rfl, ← Matrix.mul_assoc _ Z]
    apply (sub_estimate _ _).trans
    linarith only [hh,h₀]
  change 2 * |pair Q (Y * J * W)| ≤ _
  rw [Matrix.mul_assoc, show J * W = (W * Jᵀ)ᵀ by rw [transpose_mul, hw, transpose_transpose],
    move_high _ _ _ _ _ hz]
  apply (pair_estimate _ _).trans
  apply add_le_add hQ
  exact (hy.bound _).trans_eq (by rw [energy_transpose])

/-- Outside factors can be signed. Their absolute values are dominated by w. -/
def total (μ : H → ℝ) (ν : G → ℝ) (r : H → G → ℝ)
    (X : H → G → Matrix A A ℝ) (Y : H → G → Matrix B B ℝ) (W : H → G → Matrix C C ℝ)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ) : ℝ :=
  ∑ h, ∑ k, r h k * (μ h * ν k * form F J Z (X h k) (Y h k) (W h k))

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem total_rotate (μ : H → ℝ) (ν : G → ℝ) (r : H → G → ℝ)
    (X : H → G → Matrix A A ℝ) (Y : H → G → Matrix B B ℝ) (W : H → G → Matrix C C ℝ)
    (hx : ∀ h k, (X h k)ᵀ = X h k) (hy : ∀ h k, (Y h k)ᵀ = Y h k)
    (hw : ∀ h k, (W h k)ᵀ = W h k)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ) :
    total μ ν r X Y W F J Z = total μ ν r Y W X Jᵀ Zᵀ F :=
  sum_congr rfl fun h _ => sum_congr rfl fun k _ => by
    rw [form_rotate _ _ _ _ _ _ (hx h k) (hy h k) (hw h k)]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem total_sub (μ : H → ℝ) (ν : G → ℝ) (r : H → G → ℝ)
    (X : H → G → Matrix A A ℝ) (Y : H → G → Matrix B B ℝ) (W : H → G → Matrix C C ℝ)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z Z' : Matrix A C ℝ) :
    total μ ν r X Y W F J (Z - Z') =
      total μ ν r X Y W F J Z - total μ ν r X Y W F J Z' := by
  simp only [total, form_sub, mul_sub, sum_sub_distrib]

variable {K M : ℝ} {μ : H → ℝ} {ν : G → ℝ} {w r : H → G → ℝ}
  {X : H → G → Matrix A A ℝ} {Y : H → G → Matrix B B ℝ} {W : H → G → Matrix C C ℝ}

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem total_estimate (hw : Marginals μ ν w K M) (hr : ∀ h k, |r h k| ≤ w h k)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ)
    (U V : H → G → ℝ) (c d : ℝ)
    (h₀ : ∀ h k, 2 * |form F J Z (X h k) (Y h k) (W h k)| ≤ c * U h k + d * V h k) :
    2 * |total μ ν r X Y W F J Z| ≤
      c * (∑ h, ∑ k, w h k * (μ h * ν k * U h k)) +
      d * (∑ h, ∑ k, w h k * (μ h * ν k * V h k)) := by
  unfold total
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Finset.mul_sum, Finset.mul_sum _ _ c, Finset.mul_sum _ _ d, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Finset.mul_sum, Finset.mul_sum _ _ c, Finset.mul_sum _ _ d, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have hn := mul_nonneg (hw.left h) (hw.right k)
  rw [abs_mul, abs_mul, abs_of_nonneg hn]
  have h₁ := mul_le_mul_of_nonneg_left (h₀ h k) (mul_nonneg (hw.nonneg h k) hn)
  have h₂ := mul_le_mul_of_nonneg_right (hr h k)
    (mul_nonneg hn (abs_nonneg (form F J Z (X h k) (Y h k) (W h k))))
  linarith only [h₁,h₂]

variable [DecidableEq H] [DecidableEq G]

/-- One complete band estimate with the outside weight and its marginal
bounds. The other two edges can have any cutoff between t and l. -/
theorem weighted_band {δ t l u v D : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hkδ : K * δ ≤ t ^ 2) (hl : l ^ 2 ≤ 4 * t ^ 2)
    (hu : t ≤ u) (hu' : u ≤ l) (hv : t ≤ v) (hv' : v ≤ l) (hD : 0 ≤ D)
    (hw : Marginals μ ν w K M) (hr : ∀ h k, |r h k| ≤ w h k)
    (Sa : Star μ ν X) (Sc : Star μ ν W)
    (hx : ∀ h k, (X h k)ᵀ = X h k) (hy : ∀ h k, Mask (Y h k) D)
    (hz : ∀ h k, (W h k)ᵀ = W h k)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ) :
    2 * |total μ ν r X Y W (cut F u) (cut J v) (cut Z l - cut Z t)| ≤
      64 * M * l * (Sa.cost δ Z Fᵀ + D * Sc.cost δ Zᵀ Jᵀ) := by
  have hp := ht.trans_le (hu.trans hu')
  have h₁ := endpoint_weighted hd ht (hkδ.trans (pow_le_pow_left₀ ht.le hu 2))
    ((pow_le_pow_left₀ (ht.le.trans hu) hu' 2).trans hl) hw Sa Z Fᵀ
  have h₂ := endpoint_weighted hd ht (hkδ.trans (pow_le_pow_left₀ ht.le hv 2))
    ((pow_le_pow_left₀ (ht.le.trans hv) hv' 2).trans hl) hw Sc Zᵀ Jᵀ
  apply le_trans _ (le_trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le)
      (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp.le hD))) (le_of_eq (by ring)))
  apply total_estimate hw hr
  intro h k
  have hh := band_pointwise (cut F u) (cut J v) Z (X h k) (Y h k) (W h k)
    (hx h k) (hz h k) (hy h k) ht.le (hu.trans hu') hp
  rw [cut_transpose, cut_transpose, mul_add, ← mul_assoc l D] at hh
  simpa only [transpose_transpose] using hh

/-- After both ordinary edges are cut down, the high part of the third
edge costs the unprojected star at A and the full Hessian at C. -/
theorem weighted_exceptional {δ t D : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hkδ : K * δ ≤ t ^ 2) (hD : 0 ≤ D)
    (hw : Marginals μ ν w K M) (hr : ∀ h k, |r h k| ≤ w h k)
    (Sc : Star μ ν W) (hy : ∀ h k, Mask (Y h k) D)
    (hz : ∀ h k, (W h k)ᵀ = W h k)
    (F : Matrix B A ℝ) (J : Matrix B C ℝ) (Z : Matrix A C ℝ) :
    2 * |total μ ν r X Y W (cut F t) (cut J t) (Z - cut Z t)| ≤
      4 * (∑ h, ∑ k, w h k * (μ h * ν k * energy (F * X h k * Z))) +
      D * (64 * M * Sc.cost δ Zᵀ Jᵀ) := by
  have hh := endpoint_weighted hd ht hkδ
    (show t ^ 2 ≤ 4 * t ^ 2 by nlinarith [sq_nonneg t]) hw Sc Zᵀ Jᵀ
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hD))
  apply total_estimate hw hr
  intro h k
  simpa only [cut_transpose, transpose_transpose] using
    exceptional_pointwise F (cut J t) Z (X h k) (Y h k) (W h k) (hz h k) (hy h k) t

end Entangled.Modes
