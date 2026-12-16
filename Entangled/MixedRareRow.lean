module

public import Entangled.MixedResolvent
public import Entangled.MixedRow

/-!
# Resolvent variation in a row measure

We complete the square at the original optimizer. The calculation uses
real rectangular matrices with possibly zero rows. The last inequality
is the symmetric finite row estimate of the distinguished-edge lemma.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def action (l : ℝ) (S : Matrix I J ℝ) (Z : Matrix J K ℝ) :=
  Z - l • (Sᵀ * (S * Z))

omit [Fintype K] in
theorem action_sub (l : ℝ) (S : Matrix I J ℝ) (Z W : Matrix J K ℝ) :
    action l S (Z - W) = action l S Z - action l S W := by
  simp only [action, Matrix.mul_sub, smul_sub]
  abel

theorem action_symm (l : ℝ) (S : Matrix I J ℝ) (Z W : Matrix J K ℝ) :
    hsDot Z (action l S W) = hsDot W (action l S Z) := by
  simp only [action, hsDot_sub', hsDot_smul', ← hsDot_left]
  rw [hsDot_comm Z, hsDot_comm (S * Z)]

theorem action_form (l : ℝ) (S : Matrix I J ℝ) (Z : Matrix J K ℝ) :
    hsDot Z (action l S Z) = energy Z - l * energy (S * Z) := by
  rw [action, hsDot_sub', hsDot_smul', ← hsDot_left, hsDot_self, hsDot_self]

theorem energy_sub_scaled (l : ℝ) (Z W : Matrix J K ℝ) :
    energy (Z - l • W) = energy Z - 2 * l * hsDot Z W + l ^ 2 * energy W := by
  rw [← hsDot_self, hsDot_sub, hsDot_smul, hsDot_sub', hsDot_sub', hsDot_smul',
    hsDot_smul', hsDot_comm W, hsDot_self, hsDot_self]
  ring

theorem action_lower {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ≤ 1) {S : Matrix I J ℝ}
    (hs : opSq Sᵀ b) (Z : Matrix J K ℝ) :
    energy (action l S Z) ≤ hsDot Z (action l S Z) := by
  rw [action_form, action, energy_sub_scaled, ← hsDot_left, hsDot_self]
  have hh := mul_le_mul_of_nonneg_left (hs.mul (S * Z)) (sq_nonneg l)
  have he := mul_le_mul_of_nonneg_right hb (mul_nonneg hl (energy_nonneg (S * Z)))
  linarith only [hh,he]

variable [DecidableEq I]

def optimizer (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ) :=
  Sᵀ * (res l S * C)

/-- Eλ = tr(CCᵀ SSᵀ R), written as a real pairing. -/
def rarePotential (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ) :=
  hsDot (C * Cᵀ) (resProduct l S)

omit [Fintype K] in
theorem optimizer_eq {l : ℝ} {S : Matrix I J ℝ} (h : small l S) (C : Matrix I K ℝ) :
    res l S * C = C + l • (S * optimizer l S C) := by
  conv_lhs => rw [res_eq h]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [optimizer, resProduct, Matrix.mul_assoc]

omit [Fintype K] in
theorem optimizer_action {l : ℝ} {S : Matrix I J ℝ} (h : small l S) (C : Matrix I K ℝ) :
    action l S (optimizer l S C) = Sᵀ * C := by
  have hh := congrArg (fun Z : Matrix I K ℝ => Sᵀ * Z) (optimizer_eq h C)
  rw [Matrix.mul_add, Matrix.mul_smul] at hh
  exact sub_eq_iff_eq_add.mpr hh

theorem rare_eq (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ) :
    rarePotential l S C = hsDot (optimizer l S C) (Sᵀ * C) := by
  rw [rarePotential, hsDot_right, transpose_transpose, hsDot_comm, resProduct,
    Matrix.mul_assoc, Matrix.mul_assoc, hsDot_left, optimizer]

theorem rare_nonneg {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4) {S : Matrix I J ℝ}
    (hs : opSq Sᵀ b) (C : Matrix I K ℝ) :
    energy (Sᵀ * C) ≤ rarePotential l S C := by
  have h := action_lower hl (show l * b ≤ 1 by linarith) hs (optimizer l S C)
  rwa [optimizer_action (small_of_op hs hl hb), ← rare_eq] at h

theorem square_completion {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4)
    {S : Matrix I J ℝ} (hs : opSq Sᵀ b) (C : Matrix I K ℝ) (Z : Matrix J K ℝ) :
    2 * hsDot Z (Sᵀ * C) - hsDot Z (action l S Z) +
      energy (Sᵀ * C - action l S Z) ≤ rarePotential l S C := by
  have h := small_of_op hs hl hb
  have hh := action_lower hl (show l * b ≤ 1 by linarith) hs (optimizer l S C - Z)
  rw [action_sub, optimizer_action h, hsDot_sub, hsDot_sub', hsDot_sub', action_symm,
    optimizer_action h] at hh
  rw [rare_eq]
  linarith only [hh]

omit [Fintype J] [Fintype K] in
theorem weighted_product (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ 1 + d i) :
    (weightedRows S d)ᵀ * weightedRows C d = Sᵀ * C + Sᵀ * diagonal d * C := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply (M := (weightedRows S d)ᵀ),
    Matrix.mul_apply (M := Sᵀ * diagonal d), mul_diagonal,
    transpose_apply, weightedRows_entry]
  rw [Matrix.mul_apply (M := Sᵀ), ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [transpose_apply, mul_mul_mul_comm, Real.mul_self_sqrt (hd k)]
  ring

omit [Fintype K] in
theorem weighted_action (l : ℝ) (S : Matrix I J ℝ) (Z : Matrix J K ℝ)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ 1 + d i) :
    action l (weightedRows S d) Z = action l S Z - l • (Sᵀ * diagonal d * S * Z) := by
  simp only [action, ← Matrix.mul_assoc, weighted_product S S hd, Matrix.add_mul, smul_add]
  abel

/-- Linear term in the supporting plane at Z. -/
def rareLinear (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ) (d : I → ℝ) :=
  let Z := optimizer l S C
  2 * hsDot Z (Sᵀ * diagonal d * C) + l * hsDot Z (Sᵀ * diagonal d * S * Z)

theorem rare_support {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4)
    {S : Matrix I J ℝ} (hs : small l S) (C : Matrix I K ℝ)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ 1 + d i)
    (hu : opSq (weightedRows S d)ᵀ b) :
    rarePotential l S C + rareLinear l S C d +
      energy (Sᵀ * diagonal d * (res l S * C)) ≤
      rarePotential l (weightedRows S d) (weightedRows C d) := by
  let Z := optimizer l S C
  have hh := square_completion hl hb hu (weightedRows C d) Z
  rw [weighted_product S C hd, weighted_action l S Z hd, optimizer_action hs] at hh
  have he : Sᵀ * C + Sᵀ * diagonal d * C -
      (Sᵀ * C - l • (Sᵀ * diagonal d * S * Z)) = Sᵀ * diagonal d * (res l S * C) := by
    rw [optimizer_eq hs C, Matrix.mul_add _ C, Matrix.mul_smul, ← Matrix.mul_assoc _ S]
    change _ = Sᵀ * diagonal d * C + l • (Sᵀ * diagonal d * S * Z)
    abel
  rw [he, hsDot_add', hsDot_sub', hsDot_smul'] at hh
  rw [rare_eq l S C, rareLinear]
  unfold Z at hh
  linarith only [hh]

theorem rareLinear_neg (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ) (d : I → ℝ) :
    rareLinear l S C (-d) = -rareLinear l S C d := by
  have he : diagonal (-d) = -diagonal d := by rw [diagonal_neg]; rfl
  simp only [rareLinear, he, Matrix.mul_neg, Matrix.neg_mul, hsDot_sum, Matrix.neg_apply,
    mul_neg, sum_neg_distrib]
  ring

theorem rare_midpoint {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4)
    {S : Matrix I J ℝ} (hs : small l S) (C : Matrix I K ℝ)
    {d : I → ℝ} (hd : ∀ i, |d i| ≤ 1)
    (hp : opSq (weightedRows S d)ᵀ b) (hn : opSq (weightedRows S (-d))ᵀ b) :
    energy (Sᵀ * diagonal d * (res l S * C)) ≤
      (rarePotential l (weightedRows S d) (weightedRows C d) +
       rarePotential l (weightedRows S (-d)) (weightedRows C (-d))) / 2 -
      rarePotential l S C := by
  have h₁ := rare_support hl hb hs C (d := d) (fun i => by linarith [(abs_le.mp (hd i)).1]) hp
  have h₂ := rare_support hl hb hs C (d := -d)
    (fun i => by rw [Pi.neg_apply]; linarith [(abs_le.mp (hd i)).2]) hn
  have he : diagonal (-d) = -diagonal d := by rw [diagonal_neg]; rfl
  have hx (M : Matrix J K ℝ) : energy (-M) = energy M := by simp [energy]
  rw [rareLinear_neg, he, Matrix.mul_neg, Matrix.neg_mul, hx] at h₂
  linarith only [h₁,h₂]

omit [DecidableEq I] in
theorem hsDot_upper (A B : Matrix I K ℝ) :
    2 * hsDot A B ≤ energy A + energy B := by
  have hh := energy_nonneg (A - B)
  rw [← hsDot_self, hsDot_sub, hsDot_sub', hsDot_sub', hsDot_self, hsDot_comm B, hsDot_self] at hh
  linarith only [hh]

theorem rare_upper {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ≤ 1 / 4) {S : Matrix I J ℝ}
    (hs : opSq S b) (ht : opSq Sᵀ b) (C : Matrix I K ℝ) :
    rarePotential l S C ≤ 2 * energy (Sᵀ * C) := by
  have h := action_form l S (optimizer l S C)
  rw [optimizer_action (small_of_op ht hl hb)] at h
  have hh := hsDot_upper (optimizer l S C) (Sᵀ * C)
  have he := mul_le_mul_of_nonneg_left (hs.mul (optimizer l S C)) hl
  have hu := mul_le_mul_of_nonneg_right hb (energy_nonneg (optimizer l S C))
  rw [rare_eq]
  linarith only [hh,h,he,hu,energy_nonneg (Sᵀ * C)]

omit [DecidableEq I] [Fintype J] in
/-- Bound the norm of the j-th row of SᵀC by the absolute integral of
the j-th column of S, with the square root of the column mass included. -/
theorem rare_col (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    {r : I → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ i, rowSq C i ≤ r i ^ 2) (j : J) :
    rowSq (Sᵀ * C) j ≤ (∑ i, |S i j| * r i) ^ 2 := by
  let a := ∑ i, |S i j| * r i
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hr i).le
  have h (k : K) :
      ((Sᵀ * C) j k) ^ 2 ≤ a * ∑ i, |S i j| / r i * C i k ^ 2 := by
    rw [Matrix.mul_apply]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (abs_nonneg _) (hr i).le
    · exact fun i _ => mul_nonneg (div_nonneg (abs_nonneg _) (hr i).le) (sq_nonneg _)
    · intro i _
      have := hr i
      rw [transpose_apply, mul_pow]
      exact le_of_eq (by field_simp; simp [sq_abs, mul_comm])
  apply (sum_le_sum (s := univ) (fun k _ => h k)).trans
  rw [← Finset.mul_sum, sq, sum_comm (f := fun k i => |S i j| / r i * C i k ^ 2)]
  apply mul_le_mul_of_nonneg_left _ ha
  apply sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  have := hr i
  apply (mul_le_mul_of_nonneg_left (hc i) (div_nonneg (abs_nonneg _) this.le)).trans
  exact le_of_eq (by field_simp)

/-- Size bound from the distinguished-edge lemma. Here r and s are
the positive square roots of the two marginal atom masses. -/
theorem rare_size {l b : ℝ} (hl : 0 ≤ l) (hb : l * b ^ 2 ≤ 1 / 4) (hb' : 0 ≤ b)
    {S : Matrix I J ℝ} (C : Matrix I K ℝ) {r : I → ℝ} {s : J → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (hc : ∀ i, rowSq C i ≤ r i ^ 2)
    (hu : schurBound S b r s) :
    0 ≤ rarePotential l S C ∧ rarePotential l S C ≤
      2 * b * ∑ j, (∑ i, |S i j| * r i) * s j := by
  have ht := hu.flip.op hs hr hb'
  refine ⟨(energy_nonneg _).trans (rare_nonneg hl hb ht C), ?_⟩
  apply (rare_upper hl hb (hu.op hr hs hb') ht C).trans
  rw [mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j _
  apply (rare_col S C hr hc j).trans
  rw [sq, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hu.col j) (sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (hr i).le)

end Entangled.Spectral
