module

public import Entangled.MixedRow

/-!
# Revealing a row digit under an edgewise uniform law

The conditional child law is computed directly from the two-digit
probabilities. The column cost of one edge, evaluated after row
refinement, is controlled by the total increment of its trace potential.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Ω] {q : ℕ} [NeZero q]

def conditional (p : Ω → ℝ) (u : Ω → Fin q) (a : Fin q) (ω : Ω) : ℝ :=
  if u ω = a then q * p ω else 0

omit [NeZero q] [Fintype Ω] in
theorem conditional_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (u : Ω → Fin q) (a : Fin q) (ω : Ω) : 0 ≤ conditional p u a ω := by
  unfold conditional
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (hp ω)
  · exact le_rfl

theorem conditional_mass {p : Ω → ℝ} {u v : Ω → Fin q}
    (h : ∀ a b, (∑ ω, if (u ω, v ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (a : Fin q) : ∑ ω, conditional p u a ω = 1 := by
  have hh := row_uniform p u v h (fun b => if b = a then (q : ℝ) else 0)
  rw [← Finset.sum_div, sum_ite_eq', ite_eq_left (mem_univ _),
    div_self (by exact_mod_cast (NeZero.ne q))] at hh
  simpa only [conditional, mul_comm (p _), ite_mul, zero_mul] using hh

omit [DecidableEq J] [Fintype J] in
theorem conditional_center {p : Ω → ℝ} {u v : Ω → Fin q}
    (h : ∀ a b, (∑ ω, if (u ω, v ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (a : Fin q) (y : J → Fin q) (j : J) :
    ∑ ω, conditional p u a ω * splitDir y (v ω) j = 0 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [splitDir, mul_sub, mul_one, sum_sub_distrib, conditional_mass h]
  have he (ω : Ω) : conditional p u a ω * (if v ω = y j then (q : ℝ) else 0) =
      (q : ℝ)^2 * (if (u ω, v ω) = (a,y j) then p ω else 0) := by
    by_cases h₁ : u ω = a <;> by_cases h₂ : v ω = y j <;>
      simp [conditional, h₁, h₂]; ring
  simp_rw [he, ← Finset.mul_sum, h]
  field_simp
  ring

theorem conditional_lift {p : Ω → ℝ} {u : Ω → Fin q}
    (f g : Fin q → Ω → ℝ)
    (h : ∀ a, (∑ ω, conditional p u a ω * f a ω) ≤
      ∑ ω, conditional p u a ω * g a ω) :
    (∑ ω, p ω * f (u ω) ω) ≤ ∑ ω, p ω * g (u ω) ω := by
  have he (F : Fin q → Ω → ℝ) :
      ∑ a, ∑ ω, conditional p u a ω * F a ω = q * ∑ ω, p ω * F (u ω) ω := by
    rw [sum_comm, Finset.mul_sum]
    apply sum_congr rfl
    intro ω _
    simp [conditional, ite_mul, mul_assoc]
  have hh := sum_le_sum (s := univ) (fun a _ => h a)
  rw [he, he] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))

theorem conditional_increase {p : Ω → ℝ} {u : Ω → Fin q}
    (ht : ∀ a, ∑ ω, conditional p u a ω = 1) (f : Fin q → ℝ) (g h : Fin q → Ω → ℝ)
    (hb : ∀ a, f a ≤ (∑ ω, conditional p u a ω * g a ω) + ∑ ω, conditional p u a ω * h a ω) :
    (∑ ω, p ω * f (u ω)) ≤
      (∑ ω, p ω * g (u ω) ω) + ∑ ω, p ω * h (u ω) ω := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  apply conditional_lift (fun a _ => f a) (fun a ω => g a ω + h a ω)
  intro a
  rw [← Finset.sum_mul, ht, one_mul]
  simp only [mul_add, sum_add_distrib]
  exact hb a

theorem edge_column_budget {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1) {u v : Ω → Fin q}
    (h : ∀ a b, (∑ ω, if (u ω, v ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (x : I → Fin q) (y : J → Fin q) :
    (∑ ω, p ω * gramHessian δ (rowChild A x (u ω))
      (corr (rowChild A x (u ω)) (splitDir y (v ω)))) ≤
      4 * (q : ℝ) * ((∑ ω, p ω * potential δ
        (weightedColumns (rowChild A x (u ω)) (splitDir y (v ω)))) - potential δ A) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let F a := rowChild A x a
  let d ω := splitDir y (v ω)
  let B a ω := gramHessian δ (F a) (corr (F a) (d ω))
  let G a ω := potential δ (weightedColumns (F a) (d ω))
  have hs : potential δ A ≤ ∑ ω, p ω * potential δ (F (u ω)) := by
    have hz (i : I) : ∑ ω, p ω * splitDir x (u ω) i = 0 := by
      rw [row_uniform p u v h (fun a => splitDir x a i), ← Finset.sum_div]
      simp [splitDir, sum_sub_distrib]
    have hh := weighted_jensen hd hp ht Aᵀ (fun ω => splitDir x (u ω))
      (fun ω => split_lower x (u ω)) (v := 0) (by simp) hz
    have he : weightedColumns Aᵀ 0 = Aᵀ := by
      simp [weightedColumns, diagonal_one]
    rw [he, potential_transpose] at hh
    simpa only [F, rowChild, weightedRows, potential_transpose] using hh
  have hu (a : Fin q) :
      (∑ ω, conditional p u a ω * B a ω) ≤
      ∑ ω, conditional p u a ω * (4 * q * (G a ω - potential δ (F a))) := by
    have hh := row_expectation hd hq (F a)ᵀ (conditional p u a) d
      (conditional_nonneg hp u a) (conditional_mass h a)
      (fun ω => split_lower y (v ω)) (fun ω => split_upper y (v ω))
      (conditional_center h a y)
    simp only [rowHessian, transpose_transpose] at hh
    simp_rw [mul_left_comm (conditional _ _ _ _) (4 * _), ← Finset.mul_sum, mul_sub (conditional _ _ _ _),
      sum_sub_distrib, ← Finset.sum_mul, conditional_mass h, one_mul]
    exact hh
  have hh := conditional_lift B (fun a ω => 4 * q * (G a ω - potential δ (F a))) hu
  simp_rw [mul_left_comm (p _) (4 * _), ← Finset.mul_sum, mul_sub (p _), sum_sub_distrib] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hs) (by positivity)

end Entangled.Spectral
