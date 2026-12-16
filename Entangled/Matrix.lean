module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Spectral estimates and removal of the resolvent

These lemmas address the singular-value denominators in §3 and the interpolation
step of §4 of V. Kovač, *Entangled singular integral forms associated with
undirected graphs*. The interpolation uses Mathlib's Lagrange basis and
Chebyshev polynomials. Algebraic identities apply to square matrices of
any order via an arbitrary, possibly noncommutative, real algebra.
-/

open Finset
open scoped BigOperators Real

@[expose] public noncomputable section

namespace Entangled

/-- The factor 12 in §3 for a singular value in the band (ℓ/2, ℓ]. -/
theorem shortBand {K δ ℓ s a : ℝ} (hd : K * δ ≤ ℓ ^ 2)
    (ha : 0 ≤ a) (ha' : a ≤ ℓ) (hs : ℓ / 2 < s) (hs' : s ≤ ℓ) :
    K * δ + s ^ 2 + a ^ 2 ≤ 3 * ℓ ^ 2 ∧ 3 * ℓ ^ 2 ≤ 12 * s ^ 2 := by
  have hs0 : 0 ≤ s := by linarith
  constructor
  · nlinarith [pow_le_pow_left₀ ha ha' 2, pow_le_pow_left₀ hs0 hs' 2]
  · nlinarith [pow_le_pow_left₀ (ha.trans ha') (show ℓ ≤ 2 * s by linarith) 2]

/-- The corresponding factor 3 for the large singular values in §3.4. -/
theorem longBand {K δ η s a : ℝ} (hd : K * δ ≤ η ^ 2)
    (ha : 0 ≤ a) (ha' : a ≤ η) (hs : η < s) :
    K * δ + s ^ 2 + a ^ 2 ≤ 3 * s ^ 2 := by
  nlinarith [pow_le_pow_left₀ ha ha' 2,
    pow_le_pow_left₀ (ha.trans ha') hs.le 2]

namespace Resolvent

open Polynomial

/-- The nodes from §4, with `m = m₀`, `L = λ_*` and indices 0 through m. -/
def node (m : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  L / 3 * (1 + 1 / (m : ℝ) ^ 2 - Real.cos (j * π / m))

/-- Coefficients of evaluation at zero in the Lagrange basis on the nodes. -/
def weight (m : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ (range (m + 1)).erase j, -node m L k / (node m L j - node m L k)

variable {m : ℕ} {L : ℝ}

theorem node_bounds (hm : 0 < m) (hL : 0 < L) (j : ℕ) :
    L / 3 * (1 / (m : ℝ) ^ 2) ≤ node m L j ∧ node m L j ≤ L := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 := one_div_le_one_div_of_le zero_lt_one h2
  rw [div_one] at h3
  unfold node
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.cos_le_one (j * π / m)]
  · calc
      _ ≤ L / 3 * 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.neg_one_le_cos (j * π / m)]
      _ = L := by ring

theorem node_pos (hm : 0 < m) (hL : 0 < L) (j : ℕ) : 0 < node m L j :=
  lt_of_lt_of_le (by positivity) (node_bounds hm hL j).1

theorem node_strictMono (hm : 0 < m) (hL : 0 < L) :
    StrictMonoOn (node m L) (↑(range (m + 1)) : Set ℕ) := by
  intro i _ j hj hij
  have hm' : (0 : ℝ) < m := by positivity
  have hj' : (j : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  unfold node
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_left
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hm', mul_comm π]
    exact mul_le_mul_of_nonneg_right hj' Real.pi_pos.le
  · exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos) hm'

/-- The sign of the jth coefficient alternates, starting with positive. -/
theorem weight_sign (hm : 0 < m) (hL : 0 < L) {j : ℕ} (hj : j ∈ range (m + 1)) :
    |weight m L j| = (-1 : ℝ) ^ j * weight m L j := by
  let s := (range (m + 1)).erase j
  have hc : (∏ k ∈ s, if k < j then (-1 : ℝ) else 1) = (-1 : ℝ) ^ j := by
    have hh : s.filter (· < j) = range j := by
      ext k
      simp only [s, mem_filter, mem_erase, mem_range]
      have := mem_range.mp hj
      omega
    rw [← prod_filter, hh, prod_const, card_range]
  rw [← hc, weight, Finset.abs_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k hk
  obtain ⟨hne, hk'⟩ := mem_erase.mp hk
  have hneg := neg_lt_zero.mpr (node_pos hm hL k)
  rcases hne.lt_or_gt with h | h
  · rw [ite_eq_left h, neg_one_mul, abs_of_neg]
    exact div_neg_of_neg_of_pos hneg (sub_pos.mpr (node_strictMono hm hL hk' hj h))
  · rw [ite_eq_right h.not_gt, one_mul, abs_of_pos]
    exact div_pos_of_neg_of_neg hneg (sub_neg.mpr (node_strictMono hm hL hj hk' h))

private theorem basis_zero (m : ℕ) (L : ℝ) (j : ℕ) :
    (Lagrange.basis (range (m + 1)) (node m L) j).eval 0 = weight m L j := by
  rw [Lagrange.basis, eval_prod, weight]
  apply prod_congr rfl
  intro k _
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    zero_sub, div_eq_mul_inv, mul_comm]

/-- Exact interpolation at zero, including the constant polynomial. -/
theorem interpolate_zero (hm : 0 < m) (hL : 0 < L)
    (p : ℝ[X]) (hp : p.natDegree ≤ m) :
    ∑ j ∈ range (m + 1), p.eval (node m L j) * weight m L j = p.eval 0 := by
  have hd : p.degree < ↑(range (m + 1)).card := by
    apply degree_le_natDegree.trans_lt
    rw [card_range]
    exact_mod_cast Nat.lt_succ_of_le hp
  have hi := Lagrange.eq_interpolate (node_strictMono hm hL).injOn hd
  have hz := congrArg (eval (0 : ℝ)) hi
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    basis_zero] using hz.symm

/-- All moments of positive orders up to m vanish. The mass is one. -/
theorem moments (hm : 0 < m) (hL : 0 < L) {k : ℕ} (hk : k ≤ m) :
    ∑ j ∈ range (m + 1), weight m L j * node m L j ^ k = (0 : ℝ) ^ k := by
  have hh := interpolate_zero hm hL (X ^ k) (by simpa using hk)
  simpa only [eval_pow, eval_X, mul_comm] using hh

/-- Compute the entire ℓ¹ norm of the coefficients by evaluating the shifted
Chebyshev polynomial. This is uniform in the position of the top node. -/
theorem weight_total (hm : 0 < m) (hL : 0 < L) :
    ∑ j ∈ range (m + 1), |weight m L j| =
      Real.cosh ((m : ℝ) * Real.arcosh (1 + 1 / (m : ℝ) ^ 2)) := by
  let b := 1 + 1 / (m : ℝ) ^ 2
  let q : ℝ[X] := C b - C (3 / L) * X
  let p := (Chebyshev.T ℝ (m : ℤ)).comp q
  have hq : q.natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hp : p.natDegree ≤ m := by
    unfold p
    rw [natDegree_comp, Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left m hq).trans (by simp)
  have hv (j : ℕ) : p.eval (node m L j) = (-1 : ℝ) ^ j := by
    have hne : (m : ℝ) ≠ 0 := by positivity
    have ht : q.eval (node m L j) = Real.cos (j * π / m) := by
      simp only [q, b, node, eval_sub, eval_C, eval_mul, eval_X]
      field_simp
      ring
    simp only [p, eval_comp, ht, Chebyshev.T_real_cos, Int.cast_natCast]
    rw [show (m : ℝ) * (j * π / m) = j * π by field_simp, Real.cos_nat_mul_pi]
  calc
    _ = ∑ j ∈ range (m + 1), p.eval (node m L j) * weight m L j := by
      apply sum_congr rfl
      intro j hj
      rw [weight_sign hm hL hj, hv]
    _ = p.eval 0 := interpolate_zero hm hL p hp
    _ = _ := by
      have hb : 1 ≤ b := by unfold b; exact le_add_of_nonneg_right (by positivity)
      have hh := Chebyshev.T_real_cosh (Real.arcosh b) (m : ℤ)
      rw [Real.cosh_arcosh hb, Int.cast_natCast] at hh
      simpa only [p, q, eval_comp, eval_sub, eval_mul, eval_C, eval_X, mul_zero,
        sub_zero] using hh

/-- Kernel-checked uniform bound. The factor √2 comes from
`cosh x = 1 + 2 sinh² (x/2) ≥ 1 + x²/2` for nonnegative x. -/
theorem weight_total_le (hm : 0 < m) (hL : 0 < L) :
    ∑ j ∈ range (m + 1), |weight m L j| ≤ Real.cosh (Real.sqrt 2) := by
  let b := 1 + 1 / (m : ℝ) ^ 2
  let x := Real.arcosh b
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hx : 0 ≤ x := Real.arcosh_nonneg hb
  have hhalf : 0 ≤ x / 2 := by positivity
  have hy := Real.self_le_sinh_iff.mpr hhalf
  have hc : Real.cosh (2 * (x / 2)) = b := by
    rw [show 2 * (x / 2) = x by ring]
    exact Real.cosh_arcosh hb
  rw [Real.cosh_two_mul, Real.cosh_sq] at hc
  have hs : x ^ 2 ≤ 2 / (m : ℝ) ^ 2 := by
    unfold b at hc
    rw [show 2 / (m : ℝ) ^ 2 = 2 * (1 / (m : ℝ) ^ 2) by ring]
    nlinarith [pow_le_pow_left₀ hhalf hy 2]
  rw [weight_total hm hL, Real.cosh_le_cosh]
  change |(m : ℝ) * x| ≤ |Real.sqrt 2|
  rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * x), abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)).mp hs

section Algebra

variable {A : Type*} [Ring A]

/-- Geometric series with an exact remainder. The right inverse suffices. -/
theorem geometric_expansion (Z R : A) (hR : (1 - Z) * R = 1) (n : ℕ) :
    R = (∑ k ∈ range n, Z ^ k) + Z ^ n * R := by
  have hh := congrArg (fun x : A => x * R) (geom_sum_mul_neg Z n)
  rw [mul_assoc, hR, mul_one, sub_mul, one_mul] at hh
  rw [hh, sub_add_cancel]

variable [Algebra ℝ A]

/-- The noncommutative polynomial part of the expansion collapses to 1. -/
theorem polynomial_part (hm : 0 < m) (hL : 0 < L) (X : A) :
    ∑ j ∈ range (m + 1), weight m L j •
      (∑ k ∈ range (m + 1), (node m L j • X) ^ k) = 1 := by
  simp only [Finset.smul_sum, smul_pow, smul_smul]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range (m + 1), (0 : ℝ) ^ k • X ^ k := by
      apply sum_congr rfl
      intro k hk
      rw [← Finset.sum_smul, moments hm hL (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = 1 := by
      rw [sum_range_succ']
      simp

/-- The operator called T in the proof of (recoverrow). -/
def tailOp (m : ℕ) (L : ℝ) (X : A) (R : ℕ → A) : A :=
  ∑ j ∈ range (m + 1), (weight m L j * node m L j) •
    ((node m L j • X) ^ m * R j)

/-- Exact cancellation through degree m in the resolvent interpolation. -/
theorem cancellation (hm : 0 < m) (hL : 0 < L) (X : A) (R : ℕ → A)
    (hR : ∀ j ∈ range (m + 1), (1 - node m L j • X) * R j = 1) :
    (∑ j ∈ range (m + 1), weight m L j • R j) - 1 = X * tailOp m L X R := by
  apply sub_eq_iff_eq_add'.mpr
  rw [tailOp, Finset.mul_sum]
  conv_rhs => lhs; rw [← polynomial_part hm hL X]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  calc
    _ = weight m L j • ((∑ k ∈ range (m + 1), (node m L j • X) ^ k) +
        (node m L j • X) ^ (m + 1) * R j) :=
      congrArg (weight m L j • ·) (geometric_expansion _ _ (hR j hj) (m + 1))
    _ = _ := by
      rw [smul_add, pow_succ', mul_assoc, smul_mul_assoc, smul_smul, mul_smul_comm]

end Algebra

section Norm

variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- Norm bound for the inverse at the paper's Schur threshold. -/
theorem inverse_norm {Z R : A} (hz : ‖Z‖ ≤ 1 / 4) (hR : (1 - Z) * R = 1) :
    ‖R‖ ≤ 4 / 3 := by
  have h : R = 1 + Z * R := sub_eq_iff_eq_add.mp (by simpa only [sub_mul, one_mul] using hR)
  have he : ‖R‖ ≤ 1 + ‖Z‖ * ‖R‖ := calc
    _ = ‖1 + Z * R‖ := congrArg norm h
    _ ≤ ‖(1 : A)‖ + ‖Z * R‖ := norm_add_le _ _
    _ ≤ 1 + ‖Z‖ * ‖R‖ := by rw [norm_one]; exact add_le_add_right (norm_mul_le _ _) _
  nlinarith [mul_le_mul_of_nonneg_right hz (norm_nonneg R)]

variable [NormedAlgebra ℝ A]

/-- Bound for T independent of the dimension, valid in the operator norm. -/
theorem tail_norm (hm : 0 < m) (hL : 0 < L) (hL' : L ≤ 1) (X : A) (R : ℕ → A)
    (hx : L * ‖X‖ ≤ 1 / 4)
    (hR : ∀ j ∈ range (m + 1), (1 - node m L j • X) * R j = 1) :
    ‖tailOp m L X R‖ ≤ Real.cosh (Real.sqrt 2) * ((1 / 4 : ℝ) ^ m * (4 / 3)) := by
  unfold tailOp
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight_total_le hm hL)
    (by positivity : 0 ≤ (1 / 4 : ℝ) ^ m * (4 / 3)))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j hj
  have hp := node_pos hm hL j
  have hu := (node_bounds hm hL j).2
  have hz : ‖node m L j • X‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg X)).trans hx
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (abs_nonneg _)
  · exact mul_le_of_le_one_right (abs_nonneg _) (hu.trans hL')
  · exact norm_mul_le_of_le ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz m)) (inverse_norm hz (hR j hj))

/-- Number of interpolation steps prescribed in §4. -/
def steps (K : ℝ) : ℕ := ⌈Real.logb 2 (2 * K)⌉₊

theorem steps_bounds {K : ℝ} (hK : 2 ≤ K) :
    0 < steps K ∧ 2 * K ≤ (2 : ℝ) ^ steps K := by
  have hh : Real.logb 2 (2 * K) ≤ steps K := Nat.le_ceil _
  constructor
  · have hp := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < 2 * K)
    exact_mod_cast hp.trans_le hh
  · rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mp hh

/-- At the chosen order, the factor K² in the error is fully absorbed. -/
theorem scaled_tail {K : ℝ} (hK : 2 ≤ K) (hL : 0 < L) (hL' : L ≤ 1) (X : A)
    (R : ℕ → A) (hx : L * ‖X‖ ≤ 1 / 4)
    (hR : ∀ j ∈ range (steps K + 1), (1 - node (steps K) L j • X) * R j = 1) :
    K ^ 2 * ‖tailOp (steps K) L X R‖ ≤ Real.cosh (Real.sqrt 2) / 3 := by
  obtain ⟨hm, hk⟩ := steps_bounds hK
  have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * K by linarith) hk 2
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h2
  norm_num at h2
  have hscale : K ^ 2 * (1 / 4 : ℝ) ^ steps K ≤ 1 / 4 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  apply (mul_le_mul_of_nonneg_left (tail_norm hm hL hL' X R hx hR) (sq_nonneg K)).trans
  calc
    _ = Real.cosh (Real.sqrt 2) * (4 / 3) * (K ^ 2 * (1 / 4 : ℝ) ^ steps K) := by ring
    _ ≤ Real.cosh (Real.sqrt 2) * (4 / 3) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hscale (by have := Real.cosh_pos (Real.sqrt 2); positivity)
    _ = _ := by ring

end Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cauchy–Schwarz for the signed interpolation coefficients. -/
theorem weighted_norm_sq (hm : 0 < m) (hL : 0 < L) (v : ℕ → E) :
    ‖∑ j ∈ range (m + 1), weight m L j • v j‖ ^ 2 ≤
      Real.cosh (Real.sqrt 2) * ∑ j ∈ range (m + 1), |weight m L j| * ‖v j‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight_total_le hm hL)
    (show 0 ≤ ∑ j ∈ range (m + 1), |weight m L j| * ‖v j‖ ^ 2 from
      sum_nonneg fun _ _ => by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => abs_nonneg _) (fun j _ => by positivity)
  intro j _
  rw [norm_smul, Real.norm_eq_abs]
  exact le_of_eq (by ring)

/-- Abstract version of the row recovery step. For Hilbert–Schmidt kernels,
`F Z = S* D Z C` and the error hypothesis follows by factoring `X = S S*`
and bounding the two remaining operator norms. `B` bounds the square of
the resulting coefficient, with the factor K⁴ divided out. -/
theorem recover_row {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
    {K B : ℝ} (hK : 2 ≤ K) (hL : 0 < L) (hL' : L ≤ 1) (X : A) (R : ℕ → A)
    (hx : L * ‖X‖ ≤ 1 / 4)
    (hR : ∀ j ∈ range (steps K + 1), (1 - node (steps K) L j • X) * R j = 1)
    (F : A →ₗ[ℝ] E) (hB : 0 ≤ B)
    (hF : ∀ T : A, ‖F (X * T)‖ ^ 2 ≤ B * (K ^ 2 * ‖T‖) ^ 2) :
    ‖F 1‖ ^ 2 ≤ 2 * Real.cosh (Real.sqrt 2) *
      (∑ j ∈ range (steps K + 1), |weight (steps K) L j| * ‖F (R j)‖ ^ 2) +
      2 * B * (Real.cosh (Real.sqrt 2) / 3) ^ 2 := by
  have hm := (steps_bounds hK).1
  let T := tailOp (steps K) L X R
  let V := ∑ j ∈ range (steps K + 1), weight (steps K) L j • F (R j)
  have he : F 1 = V - F (X * T) := by
    have hh := congrArg F (cancellation hm hL X R hR)
    rw [map_sub, map_sum] at hh
    simp only [map_smul] at hh
    exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp hh).symm
  have h1 : ‖F 1‖ ≤ ‖V‖ + ‖F (X * T)‖ := he ▸ norm_sub_le _ _
  have h2 : ‖F 1‖ ^ 2 ≤ 2 * ‖V‖ ^ 2 + 2 * ‖F (X * T)‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖V‖ - ‖F (X * T)‖)]
  have he' := (hF T).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scaled_tail hK hL hL' X R hx hR) 2) hB)
  rw [mul_assoc, mul_assoc 2 B]
  apply h2.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (weighted_norm_sq hm hL (fun j => F (R j)))
    (by norm_num)) (mul_le_mul_of_nonneg_left he' (by norm_num))

end Resolvent
end Entangled

open MeasureTheory Set

namespace Entangled.Spectral

variable {δ a b : ℝ}

/-- The Hessian entry in a Gram eigenbasis, with the squared entry
of V denoted by w. -/
def integrand (a b w t : ℝ) : ℝ := w / ((t + a) * (t + b))

private theorem power_integral (hδ : 0 < δ) (w : ℝ) :
    (∫ t in Ioi δ, w * t ^ (-2 : ℝ)) = w / δ := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ]
  norm_num [Real.rpow_neg hδ.le, div_eq_mul_inv]

theorem integrable_entry (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) {w : ℝ} (hw : 0 ≤ w) :
    IntegrableOn (integrand a b w) (Ioi δ) := by
  have hh : IntegrableOn (fun t => w * t ^ (-2 : ℝ)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ).const_mul w
  apply Integrable.mono' hh
  · have hs : Measurable (integrand a b w) := by
      unfold integrand
      fun_prop
    exact hs.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := hδ.trans ht
    unfold integrand
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg ht'.le,
      Real.rpow_two, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hw (by positivity)
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) ht'.le (by positivity)

/-- Integrate only from δ+a+b, where each denominator is at most 2t. -/
theorem entry_lower (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) {w : ℝ} (hw : 0 ≤ w) :
    w / (δ + a + b) ≤ 4 * ∫ t in Ioi δ, integrand a b w t := by
  have hf := integrable_entry hδ ha hb hw
  have hg : IntegrableOn (fun t => (w / 4) * t ^ (-2 : ℝ)) (Ioi (δ + a + b)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)).const_mul _
  have hs : Ioi (δ + a + b) ⊆ Ioi δ := Ioi_subset_Ioi (by linarith)
  have hc : (∫ t in Ioi (δ + a + b), w / 4 * t ^ (-2 : ℝ)) ≤
      ∫ t in Ioi δ, integrand a b w t := by
    refine le_trans (setIntegral_mono_on hg (hf.mono_set hs) measurableSet_Ioi ?_)
      (setIntegral_mono_set hf ?_ (Filter.Eventually.of_forall hs))
    · intro t ht
      have ht' : 0 < t := hδ.trans (hs ht)
      change δ + a + b < t at ht
      unfold integrand
      rw [Real.rpow_neg ht'.le, Real.rpow_two, ← div_eq_mul_inv, div_div]
      apply div_le_div_of_nonneg_left hw (by positivity)
      rw [show 4 * t ^ 2 = (2 * t) * (2 * t) by ring]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hδ.trans ht
      change 0 ≤ w / ((t + a) * (t + b))
      positivity
  rw [power_integral (by positivity)] at hc
  calc
    _ = 4 * (w / 4 / (δ + a + b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The diagonal-coordinate formula for b. Eigenvalues are given as s.
Entries can be real or complex. -/
def hessian (δ : ℝ) (s : ι → ℝ) (V : ι → ι → E) : ℝ :=
  ∫ t in Ioi δ, ∑ i, ∑ j, integrand (s i) (s j) (‖V i j‖ ^ 2) t

/-- The first inequality of (lower), with explicit constant 4. -/
theorem lower (hδ : 0 < δ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (V : ι → ι → E) :
    (∑ i, ∑ j, ‖V i j‖ ^ 2 / (δ + s i + s j)) ≤ 4 * hessian δ s V := by
  have hi (i j : ι) := integrable_entry hδ (hs i) (hs j) (sq_nonneg ‖V i j‖)
  unfold hessian
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact entry_lower hδ (hs i) (hs j) (sq_nonneg _)

/-- The second inequality of (lower) for spectral radius at most M. -/
theorem lower_hs (hδ : 0 < δ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i, s i ≤ M) (V : ι → ι → E) :
    (∑ i, ∑ j, ‖V i j‖ ^ 2) ≤ (δ + 2 * M) * (4 * hessian δ s V) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower hδ hs V) (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have h : 0 < δ + s i + s j := by linarith [hs i, hs j]
  rw [← mul_div_assoc, le_div_iff₀ h, mul_comm (‖V i j‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (by linarith [hu i, hu j]) (sq_nonneg _)

variable [NormedSpace ℝ E]

/-- Entries of the solution W to the regularized Sylvester equation. -/
def sylvester (δ : ℝ) (s : ι → ℝ) (V : ι → ι → E) (i j : ι) : E :=
  (δ + s i + s j)⁻¹ • V i j

omit [Fintype ι] in
theorem sylvester_eq (hδ : 0 < δ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (V : ι → ι → E) (i j : ι) :
    V i j = s i • sylvester δ s V i j + s j • sylvester δ s V i j +
      δ • sylvester δ s V i j := by
  have h : 0 < δ + s i + s j := by linarith [hs i, hs j]
  rw [← add_smul, ← add_smul, show s i + s j + δ = δ + s i + s j by ring, sylvester,
    smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- Control both terms of the splitting estimate. In this basis the weight
s j on each entry corresponds to multiplication by F when G = FF*. -/
theorem sylvester_energy (hδ : 0 < δ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (V : ι → ι → E) :
    (∑ i, ∑ j, (s j + δ) * ‖sylvester δ s V i j‖ ^ 2) ≤ 4 * hessian δ s V := by
  apply le_trans _ (lower hδ hs V)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h : 0 < δ + s i + s j := by linarith [hs i, hs j]
  rw [sylvester, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  calc
    _ ≤ (δ + s i + s j) * ((δ + s i + s j)⁻¹ * ‖V i j‖) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hs i]) (sq_nonneg _)
    _ = _ := by field_simp

section Factor

variable {κ : Type*} [Fintype κ] [DecidableEq ι]

/-- Matrix product WF in the chosen eigenbasis of FF*. -/
def factor (F : ι → κ → ℝ) (W : ι → ι → ℝ) (i : ι) (k : κ) :=
  ∑ j, W i j * F j k

private theorem contract {s : ι → ℝ} (F : ι → κ → ℝ)
    (hF : ∀ i j, ∑ k, F i k * F j k = if i = j then s i else 0)
    (W : ι → ι → ℝ) (i j : ι) :
    ∑ k, factor F W i k * F j k = W i j * s j := by
  simp only [factor, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum, hF]
  simp

private theorem factor_norm {s : ι → ℝ} (F : ι → κ → ℝ)
    (hF : ∀ i j, ∑ k, F i k * F j k = if i = j then s i else 0)
    (W : ι → ι → ℝ) (i : ι) :
    ∑ k, factor F W i k ^ 2 = ∑ j, s j * W i j ^ 2 := by
  calc
    _ = ∑ k, ∑ j, W i j * (factor F W i k * F j k) := by
      apply sum_congr rfl
      intro k _
      rw [sq]
      conv_lhs => rhs; unfold factor
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, contract F hF]
      ring

/-- Factorization (factor) for real matrices given in an eigenbasis of FF*.
The witness T is WF, with W solving the regularized Sylvester equation.
The error E is √δ W. The constant 4 is independent of both dimensions. -/
theorem factorization (hδ : 0 < δ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (F : ι → κ → ℝ)
    (hF : ∀ i j, ∑ k, F i k * F j k = if i = j then s i else 0)
    (V : ι → ι → ℝ) (hV : ∀ i j, V i j = V j i) :
    ∃ (T : ι → κ → ℝ) (D : ι → ι → ℝ),
      (∀ i j, V i j = (∑ k, F i k * T j k) + (∑ k, T i k * F j k) +
        Real.sqrt δ * D i j) ∧
      (∑ i, ∑ k, T i k ^ 2) + (∑ i, ∑ j, D i j ^ 2) ≤ 4 * hessian δ s V := by
  let W := sylvester δ s V
  have hw (i j) : W j i = W i j := by
    unfold W sylvester
    rw [hV j i, show δ + s j + s i = δ + s i + s j by ring]
  refine ⟨factor F W, fun i j => Real.sqrt δ * W i j, ?_, ?_⟩
  · intro i j
    have hc : ∑ k, F i k * factor F W j k = W i j * s i := by
      simp_rw [mul_comm (F i _)]
      rw [contract F hF, hw]
    rw [hc, contract F hF, ← mul_assoc, Real.mul_self_sqrt hδ.le]
    simpa only [smul_eq_mul, W, mul_comm] using sylvester_eq hδ hs V i j
  · apply le_trans _ (sylvester_energy hδ hs V)
    apply le_of_eq
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [factor_norm F hF, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_pow, Real.sq_sqrt hδ.le, Real.norm_eq_abs, sq_abs, add_mul]

end Factor
end Entangled.Spectral

namespace Entangled.Spectral

section Weighted

variable {E : Type*} [NormedAddCommGroup E]

theorem norm_add_three_sq (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hh : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

variable [NormedSpace ℝ E]

/-- Entrywise estimate for (wd) after separating the two main terms. -/
theorem weighted_entry {δ K w : ℝ} (hd : 0 < δ) (hK : 0 < K) (hw : 0 ≤ w) (hu : w ≤ K)
    (a b : ℝ) (p q e : E) :
    w * ‖a • p + b • q + Real.sqrt δ • e‖ ^ 2 / (K * δ + a ^ 2 + b ^ 2) ≤
      3 * (w * ‖p‖ ^ 2 + w * ‖q‖ ^ 2 + ‖e‖ ^ 2) := by
  let d := K * δ + a ^ 2 + b ^ 2
  rw [div_le_iff₀ (by positivity)]
  have hh := norm_add_three_sq (a • p) (b • q) (Real.sqrt δ • e)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hd.le] at hh
  have ha : a ^ 2 ≤ d := by unfold d; nlinarith [mul_pos hK hd, sq_nonneg b]
  have hb : b ^ 2 ≤ d := by unfold d; nlinarith [mul_pos hK hd, sq_nonneg a]
  have he : w * δ ≤ d := by
    unfold d
    nlinarith [mul_le_mul_of_nonneg_right hu hd.le, sq_nonneg a, sq_nonneg b]
  apply (mul_le_mul_of_nonneg_left hh hw).trans
  nlinarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hw (sq_nonneg ‖p‖)),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hw (sq_nonneg ‖q‖)),
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖e‖)]

variable {H J I B : Type*} [Fintype H] [Fintype J] [Fintype I] [Fintype B]

/-- A finite-coordinate version of (wd). The two hypotheses on p and q
are the squared Bessel bounds for the projected factors. The weights μ and
ν are the masses of the two groups of outside cells. The error e has no
marginal bound. Its energy enters with the original product weights. -/
theorem weighted_block {δ K M : ℝ} (hd : 0 < δ) (hK : 0 < K)
    (μ : H → ℝ) (ν : J → ℝ) (w : H → J → ℝ)
    (hμ : ∀ h, 0 ≤ μ h) (hν : ∀ k, 0 ≤ ν k) (hw : ∀ h k, 0 ≤ w h k)
    (hu : ∀ h k, w h k ≤ K) (hw₁ : ∀ k, ∑ h, μ h * w h k ≤ M)
    (hw₂ : ∀ h, ∑ k, ν k * w h k ≤ M)
    (a : I → ℝ) (b : B → ℝ) (P p q e : H → J → I → B → E)
    (hs : ∀ h k i j, P h k i j = a i • p h k i j + b j • q h k i j +
      Real.sqrt δ • e h k i j)
    (T : J → ℝ) (R : H → ℝ) (ht : ∀ k, 0 ≤ T k) (hr : ∀ h, 0 ≤ R h)
    (hp : ∀ h k, ∑ i, ∑ j, ‖p h k i j‖ ^ 2 ≤ T k)
    (hq : ∀ h k, ∑ i, ∑ j, ‖q h k i j‖ ^ 2 ≤ R h) :
    (∑ h, μ h * ∑ k, ν k * ∑ i, ∑ j, w h k * ‖P h k i j‖ ^ 2 /
      (K * δ + a i ^ 2 + b j ^ 2)) ≤
      3 * (M * (∑ k, ν k * T k) + M * (∑ h, μ h * R h) +
        ∑ h, μ h * ∑ k, ν k * ∑ i, ∑ j, ‖e h k i j‖ ^ 2) := by
  have ht' : (∑ h, μ h * ∑ k, ν k * (w h k * T k)) ≤ M * ∑ k, ν k * T k := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw₁ k) (mul_nonneg (hν k) (ht k)))
    rw [Finset.sum_mul]
    exact le_of_eq (sum_congr rfl fun h _ => by ring)
  have hr' : (∑ h, μ h * ∑ k, ν k * (w h k * R h)) ≤ M * ∑ h, μ h * R h := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro h _
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw₂ h) (mul_nonneg (hμ h) (hr h)))
    rw [Finset.mul_sum, Finset.sum_mul]
    exact le_of_eq (sum_congr rfl fun k _ => by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add ht' hr') _) (by norm_num : (0 : ℝ) ≤ 3))
  rw [← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  rw [← mul_add, ← mul_add, mul_left_comm, ← sum_add_distrib, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (hμ h)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_add, ← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hν k)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left (hp h k) (hw h k))
    (mul_le_mul_of_nonneg_left (hq h k) (hw h k))) _) (by norm_num : (0 : ℝ) ≤ 3))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [hs]
  exact weighted_entry hd hK (hw h k) (hu h k) _ _ _ _ _

end Weighted

end Entangled.Spectral

namespace Entangled.Spectral

section Product

open Filter Topology
variable {δ U : ℝ}

/-- Exact integral of the scalar resolvent majorant for the two main terms. -/
theorem log_integral (hd : 0 < δ) (hu : 0 ≤ U) :
    (∫ t in Ioi δ, integrand U 0 U t) = Real.log (1 + U / δ) := by
  let f := fun t : ℝ => -Real.log (1 + U / t)
  have hf (t : ℝ) (ht : t ∈ Ici δ) : HasDerivAt f (integrand U 0 U t) t := by
    have ht' : 0 < t := hd.trans_le ht
    have hh := ((((hasDerivAt_const t U).div (hasDerivAt_id' t) ht'.ne').const_add 1).log
      (by simp only [Pi.div_apply]; positivity)).neg
    convert hh using 1
    unfold integrand
    simp only [Pi.div_apply]
    field_simp
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ => 1 + U / t) atTop (𝓝 1) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := U)).mul tendsto_inv_atTop_zero)
    simpa only [f, Function.comp_def, Real.log_one, neg_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hr).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hf
    (integrable_entry hd hu le_rfl hu) ht]
  simp [f]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Quadratic form meaning of MM* ≤ diag(s), over the reals. -/
def gramBound (M : I → J → ℝ) (s : I → ℝ) : Prop :=
  ∀ z : I → ℝ, (∑ k, (∑ i, z i * M i k) ^ 2) ≤ ∑ i, s i * z i ^ 2

/-- Resolvent contraction obtained directly by duality. It is valid even
for s i = 0 and does not divide by the singular values. -/
theorem contraction {M : I → J → ℝ} {s : I → ℝ} (hM : gramBound M s)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ U) (hU : ∀ i, s i ≤ U) {t : ℝ} (ht : 0 < t)
    (c : J → ℝ) :
    (∑ i, (∑ k, M i k * c k) ^ 2 / (t + s i)) ≤ U / (t + U) * ∑ k, c k ^ 2 := by
  let v (i : I) := ∑ k, M i k * c k
  let z (i : I) := v i / (t + s i)
  let a := ∑ i, v i ^ 2 / (t + s i)
  have he : a = ∑ k, (∑ i, z i * M i k) * c k := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [sum_comm]
    unfold a
    apply sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    change v i ^ 2 / (t + s i) = z i * v i
    rw [sq, show z i = v i / (t + s i) from rfl, div_mul_eq_mul_div]
  have hw : (∑ i, s i * z i ^ 2) ≤ U / (t + U) * a := by
    unfold a
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have hp : 0 < t + s i := by linarith [hs i]
    have h : s i / (t + s i) ≤ U / (t + U) := by
      rw [div_le_div_iff₀ hp (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (hU i) ht.le]
    apply le_trans _ (mul_le_mul_of_nonneg_right h
      (show 0 ≤ v i ^ 2 / (t + s i) by positivity))
    unfold z
    apply le_of_eq
    ring
  have hsq : a ^ 2 ≤ U / (t + U) * a * ∑ k, c k ^ 2 := by
    conv_lhs => rw [he]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    exact mul_le_mul_of_nonneg_right ((hM z).trans hw) (sum_nonneg fun _ _ => sq_nonneg _)
  change a ≤ _
  rcases le_or_gt a 0 with h | h
  · exact h.trans (by positivity)
  · rw [sq, mul_comm (U / (t + U)), mul_assoc] at hsq
    exact le_of_mul_le_mul_left hsq h

/-- Matrix entries of MN*. -/
def cross (M N : I → J → ℝ) (i j : I) : ℝ := ∑ k, M i k * N j k

/-- Squared Hilbert–Schmidt norm in orthonormal coordinates. -/
def energy (N : I → J → ℝ) : ℝ := ∑ i, ∑ k, N i k ^ 2

/-- Integrand of the Hessian on a real matrix. -/
def density (s : I → ℝ) (V : I → I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, integrand (s i) (s j) (V i j ^ 2) t

theorem cross_density {M : I → J → ℝ} {s : I → ℝ} (hM : gramBound M s)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ U) (hU : ∀ i, s i ≤ U) {t : ℝ} (ht : 0 < t)
    (N : I → J → ℝ) :
    density s (cross M N) t ≤ energy N * integrand U 0 U t := by
  unfold density energy
  rw [sum_comm, Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have hp : 0 < t + s j := by linarith [hs j]
  have hh := contraction hM hs hu hU ht (N j)
  calc
    _ = (∑ i, (∑ k, M i k * N j k) ^ 2 / (t + s i)) / (t + s j) := by
      rw [Finset.sum_div]
      simp only [integrand, cross, div_div]
    _ ≤ (U / (t + U) * ∑ k, N j k ^ 2) / t :=
      div_le_div₀ (by positivity) hh ht (by linarith [hs j])
    _ = _ := by unfold integrand; rw [add_zero]; field_simp


theorem density_transpose (s : I → ℝ) (V : I → I → ℝ) (t : ℝ) :
    density s (fun i j => V j i) t = density s V t := by
  unfold density
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold integrand
  rw [mul_comm (t + s j)]

theorem density_integrable (hd : 0 < δ) {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (V : I → I → ℝ) : IntegrableOn (density s V) (Ioi δ) := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_entry hd (hs i) (hs j) (sq_nonneg _)

theorem hessian_density (δ : ℝ) (s : I → ℝ) (V : I → I → ℝ) :
    hessian δ s V = ∫ t in Ioi δ, density s V t := by
  simp only [hessian, density, Real.norm_eq_abs, sq_abs]

/-- Integrating the cross term produces only logarithmic dependence on δ. -/
theorem cross_bound {M : I → J → ℝ} {s : I → ℝ} (hM : gramBound M s)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ U) (hU : ∀ i, s i ≤ U) (hd : 0 < δ)
    (N : I → J → ℝ) :
    hessian δ s (cross M N) ≤ energy N * Real.log (1 + U / δ) := by
  rw [hessian_density, ← log_integral hd hu, ← integral_const_mul]
  apply setIntegral_mono_on (density_integrable hd hs _) ?_ measurableSet_Ioi
  · intro t ht
    exact cross_density hM hs hu hU (hd.trans ht) N
  · exact (integrable_entry hd hu le_rfl hu).const_mul _

theorem error_bound (hd : 0 < δ) {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (F : I → I → ℝ) :
    hessian δ s (fun i j => Real.sqrt δ * F i j) ≤ energy F := by
  rw [hessian_density]
  have hi : IntegrableOn (fun t => δ * t ^ (-2 : ℝ)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hd).const_mul _
  have he : (∫ t in Ioi δ, δ * t ^ (-2 : ℝ)) = 1 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hd]
    norm_num [Real.rpow_neg hd.le, hd.ne']
  calc
    _ ≤ ∫ t in Ioi δ, energy F * (δ * t ^ (-2 : ℝ)) := by
      apply setIntegral_mono_on (density_integrable hd hs _) (hi.const_mul _) measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := hd.trans ht
      simp only [density, energy, Finset.sum_mul, Real.rpow_neg ht'.le, Real.rpow_two]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [integrand, mul_pow, Real.sq_sqrt hd.le, ← mul_assoc, mul_comm (F i j ^ 2),
        ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [sq]
      exact mul_le_mul (by linarith [hs i]) (by linarith [hs j]) ht'.le
        (by linarith [hs i])
    _ = _ := by rw [integral_const_mul, he, mul_one]

/-- Three-term bound for the Hessian. -/
theorem hessian_three (hd : 0 < δ) {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (A B C : I → I → ℝ) :
    hessian δ s (fun i j => A i j + B i j + C i j) ≤
      3 * (hessian δ s A + hessian δ s B + hessian δ s C) := by
  have ha := density_integrable hd hs A
  have hb := density_integrable hd hs B
  have hc := density_integrable hd hs C
  have hab : IntegrableOn (fun t => density s A t + density s B t) (Ioi δ) := ha.add hb
  simp only [hessian_density]
  rw [← integral_add ha hb, ← integral_add hab hc, ← integral_const_mul]
  apply setIntegral_mono_on (density_integrable hd hs _) ?_ measurableSet_Ioi
  · intro t ht
    have ht' : 0 < t := hd.trans ht
    simp only [density, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold integrand
    rw [← add_div, ← add_div, ← mul_div_assoc]
    have h := norm_add_three_sq (A i j) (B i j) (C i j)
    simp only [Real.norm_eq_abs, sq_abs] at h
    have ha' := hs i
    have hb' := hs j
    exact div_le_div_of_nonneg_right h (by positivity)
  · exact ((hab.add hc).const_mul _)

/-- Inequality (hbound), the Hessian estimate used in the product lemma.
The coordinates are an eigenbasis of Y = diag(s). The hypothesis hM
is MM* ≤ Y. No bound on the number of rows or columns occurs. -/
theorem product_hessian {M : I → J → ℝ} {s : I → ℝ} (hM : gramBound M s)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ U) (hU : ∀ i, s i ≤ U) (hd : 0 < δ)
    (N : I → J → ℝ) (F : I → I → ℝ) :
    hessian δ s (fun i j => cross M N i j + cross M N j i + Real.sqrt δ * F i j) ≤
      6 * Real.log (1 + U / δ) * energy N + 3 * energy F := by
  have he : hessian δ s (fun i j => cross M N j i) = hessian δ s (cross M N) := by
    rw [hessian_density, hessian_density]
    simp_rw [density_transpose]
  apply (hessian_three hd hs (cross M N) (fun i j => cross M N j i)
    (fun i j => Real.sqrt δ * F i j)).trans
  rw [he]
  linarith only [error_bound hd hs F, cross_bound hM hs hu hU hd N]

end Product
end Entangled.Spectral

namespace Entangled.Spectral

section Coordinates
open Matrix

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

open scoped ComplexOrder in
theorem gram_pos (F : Matrix I J ℝ) : (F * Fᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose F

theorem energy_trace (F : Matrix I J ℝ) : energy F = (F * Fᵀ).trace := by
  simp only [energy, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

variable [DecidableEq I]

/-- Eigenvalues of the row Gram matrix. -/
def spectrumOf (F : Matrix I J ℝ) : I → ℝ := (gram_pos F).isHermitian.eigenvalues

/-- Coordinate map to an orthonormal eigenbasis of the row Gram matrix. -/
def rotate (F : Matrix I J ℝ) : Matrix I I ℝ :=
  ((gram_pos F).isHermitian.eigenvectorUnitary : Matrix I I ℝ)ᵀ

/-- The spectral formula for b at FF*, with V given in the original basis. -/
def gramHessian (δ : ℝ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) : ℝ :=
  hessian δ (spectrumOf F) (rotate F * V * (rotate F)ᵀ)

theorem spectrum_nonneg (F : Matrix I J ℝ) (i : I) : 0 ≤ spectrumOf F i :=
  (gram_pos F).eigenvalues_nonneg i

theorem rotate_left (F : Matrix I J ℝ) : (rotate F)ᵀ * rotate F = 1 := by
  let U := (gram_pos F).isHermitian.eigenvectorUnitary
  have hh : (U : Matrix I I ℝ) * star (U : Matrix I I ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hh
  rw [rotate, transpose_transpose]
  exact hh

theorem rotate_right (F : Matrix I J ℝ) : rotate F * (rotate F)ᵀ = 1 := by
  have hh := Unitary.coe_star_mul_self (gram_pos F).isHermitian.eigenvectorUnitary
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hh
  rw [rotate, transpose_transpose]
  exact hh

theorem rotate_diagonal (F : Matrix I J ℝ) :
    (rotate F * F) * (rotate F * F)ᵀ = diagonal (spectrumOf F) := by
  have hh := (gram_pos F).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] at hh
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (rotate F) F Fᵀ,
    rotate, transpose_transpose]
  exact hh

theorem energy_left (O : Matrix I I ℝ) (ho : Oᵀ * O = 1) (F : Matrix I J ℝ) :
    energy (O * F) = energy F := by
  rw [energy_trace, energy_trace, transpose_mul, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, ho, Matrix.one_mul]

theorem energy_sandwich (O : Matrix I I ℝ) (ho : Oᵀ * O = 1) (V : Matrix I I ℝ) :
    energy (O * V * Oᵀ) = energy V := by
  rw [← energy_left O ho V, energy_trace, energy_trace, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (O * V) Oᵀ O, ho, Matrix.mul_one]

theorem spectrum_energy (F : Matrix I J ℝ) : ∑ i, spectrumOf F i = energy F := by
  rw [← trace_diagonal, ← rotate_diagonal, ← energy_trace, energy_left _ (rotate_left F)]

theorem spectrum_bound (F : Matrix I J ℝ) (i : I) : spectrumOf F i ≤ energy F := by
  rw [← spectrum_energy]
  exact single_le_sum (fun j _ => spectrum_nonneg F j) (mem_univ i)

/-- The factorization in the original row coordinates. No choice of eigenbasis
is required from the caller. V is an arbitrary real symmetric matrix. -/
theorem gram_factorization {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ)
    (V : Matrix I I ℝ) (hv : Vᵀ = V) :
    ∃ (T : Matrix I J ℝ) (D : Matrix I I ℝ),
      V = F * Tᵀ + T * Fᵀ + Real.sqrt δ • D ∧
      energy T + energy D ≤ 4 * gramHessian δ F V := by
  let O := rotate F
  have hl : Oᵀ * O = 1 := rotate_left F
  have hr : O * Oᵀ = 1 := rotate_right F
  let A := O * F
  let W := O * V * Oᵀ
  have ha (i j : I) : ∑ k, A i k * A j k = if i = j then spectrumOf F i else 0 := by
    change (A * Aᵀ) i j = _
    rw [show A * Aᵀ = diagonal (spectrumOf F) from rotate_diagonal F, diagonal_apply]
  have hw (i j : I) : W i j = W j i := by
    have hh : Wᵀ = W := by
      unfold W
      rw [transpose_mul, transpose_transpose, transpose_mul, hv, Matrix.mul_assoc]
    exact congrArg (fun B : Matrix I I ℝ => B j i) hh
  obtain ⟨T, D, he, hb⟩ := factorization hd (spectrum_nonneg F) A ha W hw
  let T' : Matrix I J ℝ := Matrix.of T
  let D' : Matrix I I ℝ := Matrix.of D
  have hh : W = A * T'ᵀ + T' * Aᵀ + Real.sqrt δ • D' := Matrix.ext he
  refine ⟨Oᵀ * T', Oᵀ * D' * O, ?_, ?_⟩
  · have hA : Oᵀ * A = F := by rw [show A = O * F from rfl, ← Matrix.mul_assoc,
      hl, Matrix.one_mul]
    calc
      V = Oᵀ * W * O := by
        unfold W
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul,
          Matrix.mul_assoc, hl, Matrix.mul_one]
      _ = _ := by
        rw [hh]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        have ht : Aᵀ * O = Fᵀ := by
          simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hA
        rw [← Matrix.mul_assoc Oᵀ A T'ᵀ, hA, Matrix.mul_assoc F,
          transpose_mul Oᵀ T', transpose_transpose, ← Matrix.mul_assoc Oᵀ T' Aᵀ,
          Matrix.mul_assoc (Oᵀ * T'), ht]
  · have href : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose, hr]
    have hed : energy (Oᵀ * D' * O) = energy D' := by
      simpa only [transpose_transpose] using energy_sandwich Oᵀ href D'
    rw [energy_left Oᵀ href, hed]
    exact hb

/-- If M is one block of a concatenation A, then MM* ≤ AA*. -/
def dominated (M : Matrix I J ℝ) (A : Matrix I K ℝ) : Prop :=
  ∀ z : I → ℝ, (∑ k, (z ᵥ* M) k ^ 2) ≤ ∑ k, (z ᵥ* A) k ^ 2

omit [DecidableEq I] in
theorem dominated_self (M : Matrix I J ℝ) : dominated M M := fun _ => le_rfl

omit [DecidableEq I] in
theorem dominated_block (M : Matrix I J ℝ) (N : Matrix I K ℝ) :
    dominated M (Matrix.fromCols M N) := by
  intro z
  rw [Fintype.sum_sum_type]
  simp only [vecMul, dotProduct, fromCols_apply_inl, fromCols_apply_inr]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem dominated_rotate {M : Matrix I J ℝ} {A : Matrix I K ℝ} (hd : dominated M A) :
    gramBound (rotate A * M) (spectrumOf A) := by
  intro z
  let O := rotate A
  change (∑ k, (z ᵥ* (O * M)) k ^ 2) ≤ _
  rw [← vecMul_vecMul]
  apply (hd (z ᵥ* O)).trans
  simp only [vecMul_vecMul]
  let B := O * A
  have he : B * Bᵀ = diagonal (spectrumOf A) := rotate_diagonal A
  have hh : ∑ k, (z ᵥ* B) k ^ 2 = z ⬝ᵥ (B * Bᵀ) *ᵥ z := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
    simp only [dotProduct, sq]
  change ∑ k, (z ᵥ* B) k ^ 2 ≤ _
  rw [hh, he]
  apply le_of_eq
  simp only [dotProduct, mulVec, diagonal_apply]
  apply sum_congr rfl
  intro i _
  simp [sq, mul_left_comm]

/-- Covariant version of (hbound), diagonalizing AA* by Mathlib's spectral theorem. -/
theorem gram_product_hessian {δ : ℝ} (hd : 0 < δ)
    {A : Matrix I K ℝ} {M : Matrix I J ℝ} (hM : dominated M A)
    (N : Matrix I J ℝ) (D : Matrix I I ℝ) :
    gramHessian δ A (M * Nᵀ + N * Mᵀ + Real.sqrt δ • D) ≤
      6 * Real.log (1 + energy A / δ) * energy N + 3 * energy D := by
  let O := rotate A
  have ho : Oᵀ * O = 1 := rotate_left A
  have hu : 0 ≤ energy A := by unfold energy; positivity
  have hh := product_hessian (dominated_rotate hM) (spectrum_nonneg A) hu
    (spectrum_bound A) hd (O * N) (O * D * Oᵀ)
  rw [energy_left O ho, energy_sandwich O ho] at hh
  apply le_trans _ hh
  apply le_of_eq
  unfold gramHessian
  have he : O * (M * Nᵀ + N * Mᵀ + Real.sqrt δ • D) * Oᵀ =
      O * M * (O * N)ᵀ + O * N * (O * M)ᵀ + Real.sqrt δ • (O * D * Oᵀ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      transpose_mul, Matrix.mul_assoc]
  rw [show rotate A = O from rfl, he]
  congr 1
  funext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    transpose_apply, cross]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Form the star block by keeping the two sets of column variables separate. -/
def rowTensor (F : Matrix I J ℝ) (H : Matrix I K ℝ) : Matrix I (J × K) ℝ :=
  Matrix.of fun i jk => F i jk.1 * H i jk.2

omit [DecidableEq I] [Fintype I] in
theorem rowTensor_gram (F T : Matrix I J ℝ) (H : Matrix I K ℝ) :
    (F * Tᵀ) ⊙ (H * Hᵀ) = rowTensor F H * (rowTensor T H)ᵀ := by
  ext i j
  simp only [hadamard_apply, Matrix.mul_apply, transpose_apply, rowTensor, of_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

omit [DecidableEq I] in
theorem rowTensor_energy (T : Matrix I J ℝ) {H : Matrix I K ℝ} {C : ℝ}
    (hh : ∀ i, ∑ k, H i k ^ 2 ≤ C) :
    energy (rowTensor T H) ≤ C * energy T := by
  simp only [energy, rowTensor, of_apply, Fintype.sum_prod_type, mul_pow, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← Finset.mul_sum, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hh i) (sq_nonneg _)

omit [DecidableEq I] in
theorem hadamard_energy (D : Matrix I I ℝ) {H : Matrix I K ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ i, ∑ k, H i k ^ 2 ≤ C) :
    energy (D ⊙ (H * Hᵀ)) ≤ C ^ 2 * energy D := by
  simp only [energy, hadamard_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← Finset.mul_sum, mul_pow, mul_comm (D i j ^ 2), sq C]
  exact mul_le_mul_of_nonneg_right ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (hh i) (hh j) (by positivity) hc)) (sq_nonneg _)

theorem gramHessian_nonneg {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    0 ≤ gramHessian δ F V := by
  unfold gramHessian
  have hh := lower hd (spectrum_nonneg F) (rotate F * V * (rotate F)ᵀ)
  have he : 0 ≤ 4 * hessian δ (spectrumOf F) (rotate F * V * (rotate F)ᵀ) := by
    refine le_trans ?_ hh
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    have hi := spectrum_nonneg F i
    have hj := spectrum_nonneg F j
    positivity
  linarith

/-- The diagonal Hessian estimate in the product lemma, for any star block
`rowTensor F H` dominated by the full matrix A. The other column factors
are grouped as H. Its squared row norms are at most C. The direction V
may be any symmetric matrix. The constant grows logarithmically in 1/δ. -/
theorem pure_product {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (F : Matrix I J ℝ) (H : Matrix I K ℝ) (A : Matrix I L ℝ)
    (hh : ∀ i, ∑ k, H i k ^ 2 ≤ C) (ha : dominated (rowTensor F H) A)
    (V : Matrix I I ℝ) (hv : Vᵀ = V) :
    0 ≤ gramHessian δ A (V ⊙ (H * Hᵀ)) ∧
    gramHessian δ A (V ⊙ (H * Hᵀ)) ≤
      (24 * Real.log (1 + energy A / δ) * C + 12 * C ^ 2) * gramHessian δ F V := by
  refine ⟨gramHessian_nonneg hd _ _, ?_⟩
  obtain ⟨T, D, he, hb⟩ := gram_factorization hd F V hv
  have ht : energy T ≤ 4 * gramHessian δ F V :=
    (le_add_of_nonneg_right (by unfold energy; positivity : 0 ≤ energy D)).trans hb
  have hd' : energy D ≤ 4 * gramHessian δ F V :=
    (le_add_of_nonneg_left (by unfold energy; positivity : 0 ≤ energy T)).trans hb
  have hl : 0 ≤ Real.log (1 + energy A / δ) := by
    apply Real.log_nonneg
    apply le_add_of_nonneg_right
    unfold energy
    positivity
  have hp := gram_product_hessian hd ha (rowTensor T H) (D ⊙ (H * Hᵀ))
  conv_lhs =>
    rw [he, add_hadamard, add_hadamard, smul_hadamard, rowTensor_gram, rowTensor_gram]
  apply hp.trans
  calc
    _ ≤ 6 * Real.log (1 + energy A / δ) * (C * (4 * gramHessian δ F V)) +
        3 * (C ^ 2 * (4 * gramHessian δ F V)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ((rowTensor_energy T hh).trans
          (mul_le_mul_of_nonneg_left ht hc)) (by positivity)
      · exact mul_le_mul_of_nonneg_left ((hadamard_energy D hc hh).trans
          (mul_le_mul_of_nonneg_left hd' (sq_nonneg _))) (by norm_num)
    _ = _ := by ring

end Coordinates
end Entangled.Spectral

namespace Entangled.Spectral
open Finset Matrix

section Splitting

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem energy_nonneg (A : Matrix I J ℝ) : 0 ≤ energy A := by
  unfold energy
  positivity

theorem energy_transpose (A : Matrix I J ℝ) : energy Aᵀ = energy A := by
  rw [energy_trace, energy_trace, transpose_transpose, trace_mul_comm]

theorem energy_rows (A : Matrix (J ⊕ K) I ℝ) :
    energy A = energy A.toRows₁ + energy A.toRows₂ := by
  unfold energy
  rw [Fintype.sum_sum_type]
  rfl

theorem energy_cols (A : Matrix I (J ⊕ K) ℝ) :
    energy A = energy A.toCols₁ + energy A.toCols₂ := by
  simp only [energy, Fintype.sum_sum_type, Finset.sum_add_distrib, toCols₁_apply, toCols₂_apply]

/-- The basis-free second inequality in (lower), using the trace as
an upper bound for the spectral radius. -/
theorem gram_lower [DecidableEq I] {δ : ℝ} (hd : 0 < δ)
    (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    energy V ≤ (δ + 2 * energy F) * (4 * gramHessian δ F V) := by
  conv_lhs => rw [← energy_sandwich _ (rotate_left F) V]
  have he := lower_hs hd (spectrum_nonneg F) (energy_nonneg F) (spectrum_bound F) (rotate F * V * (rotate F)ᵀ)
  simpa only [energy, gramHessian, Real.norm_eq_abs, sq_abs] using he

/-- Row Hessian Hδ(J,D) = bδ(J*J,J*DJ). -/
def rowHessian [DecidableEq J] (δ : ℝ) (A : Matrix I J ℝ) (D : Matrix I I ℝ) : ℝ :=
  gramHessian δ Aᵀ (Aᵀ * D * A)

/-- Off-diagonal splitting (split) in original coordinates, with the
Hilbert–Schmidt energy estimate. Zero rows and columns are allowed. -/
theorem off_diagonal_split [DecidableEq J] [DecidableEq K] {δ : ℝ} (hd : 0 < δ)
    (X : Matrix I J ℝ) (Y : Matrix I K ℝ) (D : Matrix I I ℝ) (hs : Dᵀ = D) :
    ∃ (T : Matrix I K ℝ) (R : Matrix I J ℝ) (E : Matrix J K ℝ),
      Xᵀ * D * Y = Xᵀ * T + Rᵀ * Y + Real.sqrt δ • E ∧
      energy T + energy R + energy E ≤ 4 * rowHessian δ (fromCols X Y) D := by
  let A := fromCols X Y
  have hh : (Aᵀ * D * A)ᵀ = Aᵀ * D * A := by
    rw [transpose_mul, transpose_mul, hs, transpose_transpose, Matrix.mul_assoc]
  obtain ⟨W, F, hw, hf⟩ := gram_factorization hd Aᵀ (Aᵀ * D * A) hh
  rw [transpose_transpose] at hw
  refine ⟨W.toRows₂ᵀ, W.toRows₁ᵀ, F.toRows₁.toCols₂, ?_, ?_⟩
  · rw [transpose_transpose]
    ext i j
    exact congrArg (fun B : Matrix (J ⊕ K) (J ⊕ K) ℝ => B (Sum.inl i) (Sum.inr j)) hw
  · apply le_trans _ hf
    rw [energy_transpose, energy_transpose, energy_rows W, energy_rows F,
      energy_cols F.toRows₁]
    linarith only [energy_nonneg F.toRows₂, energy_nonneg F.toRows₁.toCols₁]

end Splitting
end Entangled.Spectral

namespace Entangled.Spectral
open Finset Matrix MeasureTheory Set

section Comparison

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The order hypothesis G G* ≤ c F F*, expressed on real test vectors. -/
def gramOrder (c : ℝ) (G : Matrix I K ℝ) (F : Matrix I J ℝ) : Prop :=
  ∀ z : I → ℝ, (∑ k, (z ᵥ* G) k ^ 2) ≤ c * ∑ j, (z ᵥ* F) j ^ 2

/-- Quadratic form of t I + F F*. -/
def directForm (F : Matrix I J ℝ) (t : ℝ) (z : I → ℝ) : ℝ :=
  t * (z ⬝ᵥ z) + ∑ j, (z ᵥ* F) j ^ 2

variable [DecidableEq I]

/-- Quadratic form of the inverse at t > 0. -/
def inverseForm (F : Matrix I J ℝ) (t : ℝ) (v : I → ℝ) : ℝ :=
  ∑ i, ((rotate F) *ᵥ v) i ^ 2 / (t + spectrumOf F i)

theorem rotated_dot (F : Matrix I J ℝ) (v z : I → ℝ) :
    (rotate F *ᵥ v) ⬝ᵥ (rotate F *ᵥ z) = v ⬝ᵥ z := by
  rw [dotProduct_mulVec, vecMul_mulVec, rotate_left, vecMul_one]

theorem direct_rotate (F : Matrix I J ℝ) (t : ℝ) (z : I → ℝ) :
    directForm F t z = ∑ i, (t + spectrumOf F i) * ((rotate F) *ᵥ z) i ^ 2 := by
  let w := rotate F *ᵥ z
  let A := rotate F * F
  have ha : w ᵥ* A = z ᵥ* F := by
    unfold w A
    rw [vecMul_mulVec, ← Matrix.mul_assoc, rotate_left, Matrix.one_mul]
  have hw : w ⬝ᵥ ((diagonal (spectrumOf F)) *ᵥ w) = ∑ j, (z ᵥ* F) j ^ 2 := by
    rw [← rotate_diagonal, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose,
      show w ᵥ* (rotate F * F) = z ᵥ* F from ha]
    simp only [dotProduct, sq]
  unfold directForm
  rw [← rotated_dot F z z, ← hw]
  change t * (w ⬝ᵥ w) + w ⬝ᵥ (diagonal (spectrumOf F)) *ᵥ w =
    ∑ i, (t + spectrumOf F i) * w i ^ 2
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem form_cauchy (F : Matrix I J ℝ) {t : ℝ} (ht : 0 < t) (v z : I → ℝ) :
    (v ⬝ᵥ z) ^ 2 ≤ inverseForm F t v * directForm F t z := by
  rw [← rotated_dot F v z, direct_rotate]
  unfold inverseForm dotProduct
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    have := spectrum_nonneg F i
    positivity
  · intro i _
    have := spectrum_nonneg F i
    positivity
  · intro i _
    have := spectrum_nonneg F i
    apply le_of_eq
    field_simp

theorem form_optimizer (F : Matrix I J ℝ) {t : ℝ} (ht : 0 < t) (v : I → ℝ) :
    ∃ z, v ⬝ᵥ z = inverseForm F t v ∧ directForm F t z = inverseForm F t v := by
  let y (i : I) := (rotate F *ᵥ v) i / (t + spectrumOf F i)
  have he : rotate F *ᵥ (rotate F)ᵀ *ᵥ y = y := by
    rw [mulVec_mulVec, rotate_right, one_mulVec]
  refine ⟨(rotate F)ᵀ *ᵥ y, ?_, ?_⟩
  · rw [← rotated_dot F, he]
    unfold inverseForm dotProduct y
    exact sum_congr rfl fun _ _ => by ring
  · rw [direct_rotate, he]
    unfold inverseForm y
    apply sum_congr rfl
    intro i _
    have := spectrum_nonneg F i
    field_simp

theorem inverse_order {G : Matrix I K ℝ} {F : Matrix I J ℝ} {c t : ℝ}
    (hc : 1 ≤ c) (h : gramOrder c G F) (ht : 0 < t) (v : I → ℝ) :
    inverseForm F t v ≤ c * inverseForm G t v := by
  obtain ⟨z, hv, hz⟩ := form_optimizer F ht v
  have hp : 0 ≤ inverseForm G t v := sum_nonneg fun i _ => by
    have := spectrum_nonneg G i
    positivity
  have hd : directForm G t z ≤ c * directForm F t z := by
    unfold directForm
    rw [mul_add]
    apply add_le_add _ (h z)
    apply le_mul_of_one_le_left _ hc
    exact mul_nonneg ht.le (sum_nonneg fun _ _ => mul_self_nonneg _)
  have hsq := (form_cauchy G ht v z).trans (mul_le_mul_of_nonneg_left hd hp)
  rw [hv, hz, sq, ← mul_assoc, mul_comm (inverseForm G t v)] at hsq
  rcases le_or_gt (inverseForm F t v) 0 with he | he
  · exact he.trans (mul_nonneg (by linarith) hp)
  · exact le_of_mul_le_mul_right hsq he

/-- Applying the two resolvents in possibly different eigenbases. -/
def mixedDensity (F : Matrix I J ℝ) (P : Matrix I L ℝ) (V : Matrix I I ℝ) (t : ℝ) :=
  ∑ i, ∑ j, ((rotate F * V * (rotate P)ᵀ) i j) ^ 2 /
    ((t + spectrumOf F i) * (t + spectrumOf P j))

theorem mixed_transpose (F : Matrix I J ℝ) (P : Matrix I L ℝ) (V : Matrix I I ℝ) (t : ℝ) :
    mixedDensity F P V t = mixedDensity P F Vᵀ t := by
  have he : rotate P * Vᵀ * (rotate F)ᵀ = (rotate F * V * (rotate P)ᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose, transpose_mul, Matrix.mul_assoc]
  unfold mixedDensity
  rw [he, sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [transpose_apply, mul_comm (t + spectrumOf F i)]

theorem mixed_inverse (F : Matrix I J ℝ) (P : Matrix I L ℝ) (V : Matrix I I ℝ) (t : ℝ) :
    mixedDensity F P V t =
    ∑ j, inverseForm F t ((V * (rotate P)ᵀ).col j) / (t + spectrumOf P j) := by
  unfold mixedDensity inverseForm
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [div_div, Matrix.mul_assoc]
  rfl

theorem mixed_order {G : Matrix I K ℝ} {F : Matrix I J ℝ} {c t : ℝ}
    (hc : 1 ≤ c) (h : gramOrder c G F) (ht : 0 < t) (P : Matrix I L ℝ) (V : Matrix I I ℝ) :
    mixedDensity F P V t ≤ c * mixedDensity G P V t := by
  rw [mixed_inverse, mixed_inverse, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_div_assoc]
  have := spectrum_nonneg P j
  exact div_le_div_of_nonneg_right (inverse_order hc h ht _) (by positivity)

/-- Hessian comparison (order) for arbitrary real Gram matrices.
No invertibility hypothesis on either Gram matrix is used. -/
theorem hessian_order {G : Matrix I K ℝ} {F : Matrix I J ℝ} {c δ : ℝ}
    (hd : 0 < δ) (hc : 1 ≤ c) (h : gramOrder c G F) (V : Matrix I I ℝ) :
    gramHessian δ F V ≤ c ^ 2 * gramHessian δ G V := by
  unfold gramHessian
  erw [hessian_density, hessian_density, ← integral_const_mul]
  apply setIntegral_mono_on (density_integrable hd (spectrum_nonneg F) _)
    ((density_integrable hd (spectrum_nonneg G) _).const_mul _) measurableSet_Ioi
  intro t ht
  change mixedDensity F F V t ≤ c ^ 2 * mixedDensity G G V t
  rw [sq, mul_assoc]
  apply (mixed_order hc h (hd.trans ht) F V).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [mixed_transpose, mixed_transpose G G]
  exact mixed_order hc h (hd.trans ht) G Vᵀ

end Comparison
end Entangled.Spectral

namespace Entangled.Spectral
open Finset Matrix MeasureTheory Set

section Trace

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]

/-- Scalar summand of the trace functional Φδ. -/
def phi (δ x : ℝ) : ℝ := (x + δ) * Real.log (1 + x / δ) - x

/-- Scalar increment after subtracting the first-order term. -/
def gap (δ x y : ℝ) :=
  phi δ y - phi δ x - Real.log (1 + x / δ) * (y - x)

theorem gap_nonneg {δ x y : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ gap δ x y := by
  have h := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (1 + x / δ) / (1 + y / δ))
  rw [Real.log_div (by positivity) (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ y + δ by positivity)
  have he : (y + δ) * ((1 + x / δ) / (1 + y / δ) - 1) = x - y := by
    field_simp
    ring
  rw [he] at h'
  unfold gap phi
  linarith

/-- The trace of Φδ on the row Gram matrix FF*. -/
def potential (δ : ℝ) (F : Matrix I J ℝ) : ℝ := ∑ i, phi δ (spectrumOf F i)

/-- The trace pairing tr(log(I + FF*/δ) V). -/
def logPair (δ : ℝ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) : ℝ :=
  ∑ i, Real.log (1 + spectrumOf F i / δ) * (rotate F * V * (rotate F)ᵀ) i i

/-- Increment from FF* to GG* after subtracting the log pairing at FF*. -/
def remainder (δ : ℝ) (F : Matrix I J ℝ) (G : Matrix I K ℝ) : ℝ :=
  potential δ G - potential δ F - logPair δ F (G * Gᵀ - F * Fᵀ)

/-- Change of orthonormal coordinates between the two Gram eigenbases. -/
def transition (F : Matrix I J ℝ) (G : Matrix I K ℝ) := rotate F * (rotate G)ᵀ

theorem transition_transpose (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    (transition F G)ᵀ = transition G F := by
  rw [transition, transition, transpose_mul, transpose_transpose]

theorem transition_row (F : Matrix I J ℝ) (G : Matrix I K ℝ) (i : I) :
    ∑ j, transition F G i j ^ 2 = 1 := by
  have he : transition F G * (transition F G)ᵀ = 1 := by
    rw [transition_transpose, transition, transition, ← Matrix.mul_assoc,
      Matrix.mul_assoc (rotate F), rotate_left, Matrix.mul_one, rotate_right]
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ite_true, sq] using
    congrArg (fun A : Matrix I I ℝ => A i i) he

theorem transition_col (F : Matrix I J ℝ) (G : Matrix I K ℝ) (j : I) :
    ∑ i, transition F G i j ^ 2 = 1 := by
  have h := transition_row G F j
  rw [← transition_transpose F G] at h
  exact h

theorem diag_gram (F : Matrix I J ℝ) :
    rotate F * (F * Fᵀ) * (rotate F)ᵀ = diagonal (spectrumOf F) := by
  rw [← rotate_diagonal, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem rotated_gap (F : Matrix I J ℝ) (G : Matrix I K ℝ) (i j : I) :
    (rotate F * (G * Gᵀ - F * Fᵀ) * (rotate G)ᵀ) i j =
      (spectrumOf G j - spectrumOf F i) * transition F G i j := by
  have h1 : rotate F * (G * Gᵀ) * (rotate G)ᵀ =
      transition F G * diagonal (spectrumOf G) := by
    rw [← diag_gram, transition, ← Matrix.mul_assoc _ _ (rotate G)ᵀ,
      ← Matrix.mul_assoc _ _ (G * Gᵀ), Matrix.mul_assoc (rotate F) (rotate G)ᵀ (rotate G), rotate_left, Matrix.mul_one]
  have h2 : rotate F * (F * Fᵀ) * (rotate G)ᵀ =
      diagonal (spectrumOf F) * transition F G := by
    rw [← diag_gram, transition, ← Matrix.mul_assoc _ _ (rotate G)ᵀ,
      Matrix.mul_assoc _ (rotate F)ᵀ, rotate_left, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

theorem transition_diagonal (F : Matrix I J ℝ) (G : Matrix I K ℝ) (i : I) :
    (rotate F * (G * Gᵀ - F * Fᵀ) * (rotate F)ᵀ) i i =
      ∑ j, (spectrumOf G j - spectrumOf F i) * transition F G i j ^ 2 := by
  let V := G * Gᵀ - F * Fᵀ
  have he : rotate F * V * (rotate F)ᵀ =
      rotate F * V * (rotate G)ᵀ * (transition F G)ᵀ := by
    rw [transition_transpose, transition, ← Matrix.mul_assoc _ _ (rotate F)ᵀ,
      Matrix.mul_assoc _ (rotate G)ᵀ, rotate_left, Matrix.mul_one]
  unfold V at he
  rw [he, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [rotated_gap, transpose_apply, mul_assoc, sq]

theorem remainder_sum (δ : ℝ) (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    remainder δ F G = ∑ i, ∑ j,
      gap δ (spectrumOf F i) (spectrumOf G j) * transition F G i j ^ 2 := by
  have hg : potential δ G = ∑ i, ∑ j, phi δ (spectrumOf G j) * transition F G i j ^ 2 := by
    rw [sum_comm]
    unfold potential
    apply sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, transition_col, mul_one]
  have hf : potential δ F = ∑ i, ∑ j, phi δ (spectrumOf F i) * transition F G i j ^ 2 := by
    unfold potential
    apply sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, transition_row, mul_one]
  rw [remainder, hg, hf, logPair, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [transition_diagonal, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold gap
  ring

/-- The trace supporting-plane inequality, including rank-deficient matrices. -/
theorem klein {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    0 ≤ remainder δ F G := by
  rw [remainder_sum]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
    (gap_nonneg hd (spectrum_nonneg F i) (spectrum_nonneg G j)) (sq_nonneg _)

theorem mixed_integral_entry {δ x y : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ) :
    (∫ t in Ioi δ, integrand x y (((y - x) * r) ^ 2) t) =
      gap δ x y * r ^ 2 + gap δ y x * r ^ 2 := by
  calc
    _ = ∫ t in Ioi δ, ((y - x) * r ^ 2) * (integrand y 0 y t - integrand x 0 x t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := hd.trans ht
      unfold integrand
      simp only [add_zero]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (integrable_entry hd hy le_rfl hy)
        (integrable_entry hd hx le_rfl hx), log_integral hd hy, log_integral hd hx]
      unfold gap
      ring

theorem mixed_integrable {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ)
    (G : Matrix I K ℝ) (V : Matrix I I ℝ) :
    IntegrableOn (mixedDensity F G V) (Ioi δ) := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_entry hd (spectrum_nonneg F i) (spectrum_nonneg G j) (sq_nonneg _)

/-- The symmetrized increment is exactly the mixed resolvent integral.
The formula also covers repeated or coinciding eigenvalues. -/
theorem symmetric_remainder {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    (∫ t in Ioi δ, mixedDensity F G (G * Gᵀ - F * Fᵀ) t) =
      remainder δ F G + remainder δ G F := by
  let V := G * Gᵀ - F * Fᵀ
  let W := rotate F * V * (rotate G)ᵀ
  let f (i j : I) := integrand (spectrumOf F i) (spectrumOf G j) (W i j ^ 2)
  have hi (i j : I) : IntegrableOn (f i j) (Ioi δ) :=
    integrable_entry hd (spectrum_nonneg F i) (spectrum_nonneg G j) (sq_nonneg _)
  change (∫ t in Ioi δ, ∑ i, ∑ j, f i j t) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    remainder_sum, remainder_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold f W V
  rw [rotated_gap, ← transition_transpose F G, transpose_apply]
  exact mixed_integral_entry hd (spectrum_nonneg F i) (spectrum_nonneg G j) _

/-- One-sided order comparison suffices for the symmetric remainder. -/
theorem symmetric_lower {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c)
    {F : Matrix I J ℝ} {G : Matrix I K ℝ} (h : gramOrder c G F) :
    gramHessian δ F (G * Gᵀ - F * Fᵀ) ≤
      c * (remainder δ F G + remainder δ G F) := by
  let V := G * Gᵀ - F * Fᵀ
  rw [← symmetric_remainder hd, ← integral_const_mul]
  unfold gramHessian
  erw [hessian_density]
  change (∫ t in Ioi δ, mixedDensity F F V t) ≤ ∫ t in Ioi δ, c * mixedDensity F G V t
  apply setIntegral_mono_on (mixed_integrable hd F F V) ((mixed_integrable hd F G V).const_mul c)
    measurableSet_Ioi
  intro t ht
  rw [mixed_transpose, mixed_transpose F G]
  exact mixed_order hc h (hd.trans ht) F Vᵀ

/-- A square root, in block columns, of the midpoint of the two row Grams. -/
def midpointFactor (F : Matrix I J ℝ) (G : Matrix I K ℝ) :=
  Real.sqrt (1 / 2) • fromCols F G

omit [DecidableEq I] [Fintype I] in
theorem midpoint_gram (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    midpointFactor F G * (midpointFactor F G)ᵀ = (1 / 2 : ℝ) • (F * Fᵀ + G * Gᵀ) := by
  rw [midpointFactor, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (by norm_num), transpose_fromCols, fromCols_mul_fromRows]

omit [DecidableEq I] in
theorem midpoint_order {c : ℝ} (hc : 1 ≤ c)
    {F : Matrix I J ℝ} {G : Matrix I K ℝ} (h : gramOrder c G F) :
    gramOrder c (midpointFactor F G) F := by
  intro z
  rw [midpointFactor, vecMul_smul, Fintype.sum_sum_type]
  simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
    fromCols_apply_inl, fromCols_apply_inr, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Finset.mul_sum]
  have h₁ := h z
  have h₂ : (∑ j, (z ᵥ* F) j ^ 2) ≤ c * ∑ j, (z ᵥ* F) j ^ 2 :=
    le_mul_of_one_le_left (by positivity) hc
  simp only [vecMul, dotProduct] at h₁ h₂
  linarith

theorem logPair_smul (δ a : ℝ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    logPair δ F (a • V) = a * logPair δ F V := by
  simp only [logPair, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem hessian_smul (δ a : ℝ) (F : Matrix I J ℝ) (V : Matrix I I ℝ) :
    gramHessian δ F (a • V) = a ^ 2 * gramHessian δ F V := by
  unfold gramHessian hessian
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, integrand, Real.norm_eq_abs, sq_abs, mul_pow, mul_div_assoc]

omit [Fintype I] [DecidableEq I] in
theorem midpoint_diff (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    midpointFactor F G * (midpointFactor F G)ᵀ - F * Fᵀ =
      (1 / 2 : ℝ) • (G * Gᵀ - F * Fᵀ) := by
  rw [midpoint_gram]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem midpoint_remainder (δ : ℝ) (F : Matrix I J ℝ) (G : Matrix I K ℝ) :
    remainder δ F G = 2 * remainder δ F (midpointFactor F G) +
      remainder δ (midpointFactor F G) F + remainder δ (midpointFactor F G) G := by
  let M := midpointFactor F G
  have he : F * Fᵀ - M * Mᵀ = (-1 / 2 : ℝ) • (G * Gᵀ - F * Fᵀ) := by
    unfold M
    rw [midpoint_gram]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have he' : G * Gᵀ - M * Mᵀ = (1 / 2 : ℝ) • (G * Gᵀ - F * Fᵀ) := by
    unfold M
    rw [midpoint_gram]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  unfold M at he he'
  simp only [remainder, midpoint_diff, he, he', logPair_smul]
  ring

/-- Finite-change bound in §4.1 via the same trace functional. We apply
the supporting-plane inequality at the midpoint and compare the two mixed
resolvents. This yields 4c in place of 2c², hence implies the stated
constant when the paper assumes c ≥ 2. -/
theorem finite_change {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c)
    {F : Matrix I J ℝ} {G : Matrix I K ℝ} (h : gramOrder c G F) :
    gramHessian δ F (G * Gᵀ - F * Fᵀ) ≤ 4 * c * remainder δ F G := by
  have hh := symmetric_lower hd hc (midpoint_order hc h)
  rw [midpoint_diff, hessian_smul] at hh
  have hn := add_nonneg (klein hd F (midpointFactor F G)) (klein hd (midpointFactor F G) G)
  rw [midpoint_remainder δ F G]
  linarith only [hh, mul_nonneg (show 0 ≤ c by linarith) hn]

end Trace
end Entangled.Spectral

namespace Entangled.Spectral
open Finset Matrix

section Densities
variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Column rescaling representing a change of density by 1 + d. -/
def weightedColumns (F : Matrix I J ℝ) (d : J → ℝ) :=
  F * diagonal (fun j => Real.sqrt (1 + d j))

omit [DecidableEq I] [Fintype I] in
theorem weighted_gram (F : Matrix I J ℝ) {d : J → ℝ} (hd : ∀ j, 0 ≤ 1 + d j) :
    weightedColumns F d * (weightedColumns F d)ᵀ - F * Fᵀ = F * diagonal d * Fᵀ := by
  let Z : Matrix J J ℝ := diagonal (fun j => Real.sqrt (1 + d j))
  have hz : Z * Zᵀ = 1 + diagonal d := by
    unfold Z
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
    congr 1
    funext j
    exact Real.mul_self_sqrt (hd j)
  change F * Z * (F * Z)ᵀ - F * Fᵀ = _
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc F Z, hz, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, add_sub_cancel_left]

omit [DecidableEq I] in
theorem weighted_order (F : Matrix I J ℝ) {d : J → ℝ} {c : ℝ}
    (hd : ∀ j, 0 ≤ 1 + d j) (hu : ∀ j, 1 + d j ≤ c) :
    gramOrder c (weightedColumns F d) F := by
  intro z
  unfold weightedColumns
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← vecMul_vecMul, vecMul_diagonal, mul_pow, Real.sq_sqrt (hd j), mul_comm c]
  exact mul_le_mul_of_nonneg_left (hu j) (sq_nonneg _)

/-- Finite increment in the row density of A. A new row may have zero mass.
The calculation is performed on the transposed matrix as in §4.1. -/
theorem row_finite_change {δ c : ℝ} (hδ : 0 < δ) (hc : 1 ≤ c)
    (A : Matrix I J ℝ) {d : I → ℝ} (hd : ∀ i, 0 ≤ 1 + d i) (hu : ∀ i, 1 + d i ≤ c) :
    rowHessian δ A (diagonal d) ≤ 4 * c *
      (potential δ (weightedColumns Aᵀ d) - potential δ Aᵀ -
        logPair δ Aᵀ (Aᵀ * diagonal d * A)) := by
  have hh := finite_change hδ hc (weighted_order Aᵀ hd hu)
  rw [remainder, weighted_gram Aᵀ hd, transpose_transpose] at hh
  exact hh

variable [Fintype Ω]

/-- The expected linear term of a finite, pointwise centered density
change is zero. No independence of the row densities is assumed. -/
theorem centered_pair (δ : ℝ) (A : Matrix I J ℝ) (p : Ω → ℝ) (d : Ω → I → ℝ)
    (hz : ∀ i, ∑ ω, p ω * d ω i = 0) :
    ∑ ω, p ω * logPair δ Aᵀ (Aᵀ * diagonal (d ω) * A) = 0 := by
  have hdiag : (∑ ω, p ω • diagonal (d ω)) = (0 : Matrix I I ℝ) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simpa only [Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, Matrix.zero_apply] using hz i
    · simp [h]
  let F := Aᵀ
  let O := rotate F
  have he : (∑ ω, O * (p ω • (F * diagonal (d ω) * A)) * Oᵀ) = 0 := by
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul _ _ A, ← Matrix.mul_smul F]
    rw [hdiag]
    simp
  simp_rw [← logPair_smul]
  unfold logPair
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← Finset.mul_sum, ← Matrix.sum_apply]
  change Real.log _ * (∑ ω, O * (p ω • (F * diagonal (d ω) * A)) * Oᵀ) i i = _
  rw [he, Matrix.zero_apply, mul_zero]

/-- The one-step expected row Hessian is controlled by the increment
of the parent trace potential. -/
theorem row_expectation {δ c : ℝ} (hδ : 0 < δ) (hc : 1 ≤ c)
    (A : Matrix I J ℝ) (p : Ω → ℝ) (d : Ω → I → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (hd : ∀ ω i, 0 ≤ 1 + d ω i) (hu : ∀ ω i, 1 + d ω i ≤ c)
    (hz : ∀ i, ∑ ω, p ω * d ω i = 0) :
    (∑ ω, p ω * rowHessian δ A (diagonal (d ω))) ≤
      4 * c * ((∑ ω, p ω * potential δ (weightedColumns Aᵀ (d ω))) - potential δ Aᵀ) := by
  apply (sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
    (row_finite_change hδ hc A (hd ω) (hu ω)) (hp ω))).trans
  apply le_of_eq
  simp_rw [mul_left_comm (p _) (4 * c), mul_sub (p _)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    centered_pair δ A p d hz, sub_zero, ← Finset.sum_mul, ht, one_mul]

end Densities
end Entangled.Spectral
