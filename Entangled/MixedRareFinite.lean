module

public import Entangled.MixedRareLinear

/-!
# Simultaneously changing all columns of a star with an exceptional edge

The estimates allow any size of the ordinary edge set s, including the
empty set. The regularization scale is explicit. Choosing δ = (2k)⁻⁴
makes the factor δ k⁴ in the exceptional-edge cost equal to 1/16.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J K : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {r : I → ℝ} {S H : Matrix I K ℝ} {F : E → Matrix I J ℝ}
  {l m δ b c k : ℝ} {s : Finset E}

def allocation (l : ℝ) (s : Finset E) := l / (2 * (s.card + 1 : ℝ))

omit [DecidableEq E] in
theorem allocation_bounds (hl : 0 < l) (hl' : l ≤ 1) (s : Finset E) :
    0 < allocation l s ∧ allocation l s ≤ 1 ∧ s.card * allocation l s ≤ l / 2 := by
  unfold allocation
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) s.card)]), ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hl]

theorem rare_V_bound (hr : ∀ i, 0 < r i) (hd : 0 < δ)
    (hl : 0 < l) (hl' : l ≤ 1) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (d : E → J → ℝ) {A : Matrix I I ℝ} (ha : Aᵀ = A) :
    |hsDot (rareV r F s d) A| ≤ l / 2 * energy (A * block r F s) +
      (8 * (s.card + 1) / l) * edgeCost δ F s d + s.card * (δ * energy A) := by
  obtain ⟨h1,h2,h3⟩ := allocation_bounds hl hl' s
  have hh := rare_single_sum hr ha zero_le_one hd h1 h2 hf d
  rw [one_mul, ← mul_assoc, show (1 : ℝ) ^ 2 / allocation l s * (4 * edgeCost δ F s d) =
    (8 * (s.card + 1) / l) * edgeCost δ F s d from by unfold allocation; field_simp; ring] at hh
  rw [rareV, hsDot_finset]
  apply (abs_sum_le_sum_abs _ _).trans
  linarith only [hh, mul_le_mul_of_nonneg_right h3 (energy_nonneg (A * block r F s))]

omit [DecidableEq K] in
theorem rare_column_aux (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m)
    (hl : 0 < l) (hl' : l ≤ 1) (hb : l * b ≤ 1 / 4) (hs : small l S)
    (hh : opSq Hᵀ b) (hp : kernelBound r (resProduct l H) δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (hc : 1 ≤ c) {d : E → J → ℝ} (h0 : ∀ e ∈ s, ∀ j, 0 ≤ 1 + d e j)
    (h1 : ∀ e ∈ s, ∀ j, 1 + d e j ≤ c)
    {U : Matrix I I ℝ} (hu : U = H * Hᵀ - S * Sᵀ) :
    let C := block r F s
    let D := block r (change F d) s;
    -((rareConst m c s + 8 * (s.card + 1) / l) * edgeCost δ F s d +
       16 * s.card * (δ * energy U)) ≤
      rarePotential l H D - rarePotential l S C - hsDot (rareV r F s d) (resProduct l S) -
        hsDot (C * Cᵀ) (res l S * U * res l S) := by
  dsimp only
  have hf' := small_of_op hh hl.le hb
  have hv : block r (change F d) s * (block r (change F d) s)ᵀ =
      block r F s * (block r F s)ᵀ + rareV r F s d + rareW r F s d := by
    rw [changed_gram r F s h0, block_gram, rareW]
    abel
  rw [rare_remainder hl hs hf' hu hv]
  have hw := (abs_le.mp (rare_high_bound hr hd hm hp hf hc d
    (fun e h j => finite_density_bound hc (h0 e h j) (h1 e h j)))).1
  have hx := (abs_le.mp (rare_V_bound hr hd hl hl' hf d (jump_symm hl hs hf'))).1
  have hj : energy (jump l S H) ≤ 16 * energy U := by
    rw [jump_eq hl hs hf' hu]
    exact sandwich_energy hs hf' U
  have hq := quadratic_lower hl.le hb hh (jump l S H * block r F s)
  linarith only [hw,hx,mul_le_mul_of_nonneg_left hq hl.le,
    mul_le_mul_of_nonneg_left hj (show 0 ≤ (s.card : ℝ) * δ by positivity),
    mul_nonneg hl.le (energy_nonneg (jump l S H * block r F s))]

def exceptionalCost (δ k : ℝ) (S : Matrix I K ℝ) (u : K → ℝ) :=
  gramHessian δ (k⁻¹ • S) (corr (k⁻¹ • S) u)

def exceptionalConst (δ k : ℝ) (S : Matrix I K ℝ) :=
  4 * (δ + 2 * energy (k⁻¹ • S : Matrix I K ℝ)) * (δ * k ^ 4)

theorem exceptional_bound (hd : 0 < δ) (hk : 0 < k) (S : Matrix I K ℝ) (u : K → ℝ) :
    δ * energy (corr S u) ≤ exceptionalConst δ k S * exceptionalCost δ k S u := by
  have he : corr S u = (k ^ 2) • corr (k⁻¹ • S) u := by
    rw [corr, corr, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul, show k ^ 2 * k⁻¹ * k⁻¹ = 1 by field_simp, one_smul]
  have ha (a : ℝ) (T : Matrix I I ℝ) : energy (a • T) = a ^ 2 * energy T := by
    simp only [energy, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [he, ha, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (gram_lower hd (k⁻¹ • S) (corr (k⁻¹ • S) u)) hd.le) (sq_nonneg _)).trans
  unfold exceptionalConst exceptionalCost
  exact le_of_eq (by ring)

/-- The finite-change lower bound with all constants displayed. -/
theorem rare_column (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m) (hk : 0 < k)
    (hl : 0 < l) (hl' : l ≤ 1) (hb : l * b ≤ 1 / 4) (hs : small l S)
    {u : K → ℝ} (hu : ∀ j, 0 ≤ 1 + u j)
    (hh : opSq (weightedColumns S u)ᵀ b)
    (hp : kernelBound r (resProduct l (weightedColumns S u)) δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (hc : 1 ≤ c) {d : E → J → ℝ} (h0 : ∀ e ∈ s, ∀ j, 0 ≤ 1 + d e j)
    (h1 : ∀ e ∈ s, ∀ j, 1 + d e j ≤ c) :
    let C := block r F s
    let D := block r (change F d) s;
    -((rareConst m c s + 8 * (s.card + 1) / l) * edgeCost δ F s d +
       16 * s.card * (exceptionalConst δ k S * exceptionalCost δ k S u)) ≤
      rarePotential l (weightedColumns S u) D - rarePotential l S C -
        hsDot (rareV r F s d) (resProduct l S) - hsDot (C * Cᵀ) (res l S * corr S u * res l S) := by
  dsimp only
  have hx := rare_column_aux hr hd hm hl hl' hb hs hh hp hf hc h0 h1
    (show corr S u = _ from (weighted_gram S hu).symm)
  exact le_trans (neg_le_neg (add_le_add_right
    (mul_le_mul_of_nonneg_left (exceptional_bound hd hk S u) (by positivity)) _)) hx

end Entangled.Spectral
