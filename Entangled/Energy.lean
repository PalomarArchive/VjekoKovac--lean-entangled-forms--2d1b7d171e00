module

public import Entangled.Summation
public import Entangled.Targets

@[expose] public section

/-!
# Weighted Cauchy–Schwarz across all generations

Mathlib's `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` is applied first to
siblings, then to levels. There is no independence hypothesis and no factor
depending on the depth. The last lemma translates real sums to the extended
nonnegative averages used in the theorem statement.
-/

namespace Entangled
open scoped ENNReal

theorem level_nonneg {D : Type*} [Fintype D]
    (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d)
    (f : List D → ℝ) (hf : ∀ t, 0 ≤ f t) (n : ℕ) (u : List D) :
    0 ≤ level w n u f := by
  induction n generalizing u with
  | zero => exact hf u
  | succ n ih =>
    rw [level]
    exact Finset.sum_nonneg fun d _ => mul_nonneg (hw u d) (ih (d :: u))

theorem level_cauchy {D : Type*} [Fintype D]
    (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d)
    (c a b : List D → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hc : ∀ t, c t ^ 2 ≤ a t * b t) (n : ℕ) (u : List D) :
    (level w n u c)^2 ≤ level w n u a * level w n u b := by
  induction n generalizing u with
  | zero => exact hc u
  | succ n ih =>
    rw [level, level, level]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun d _ => mul_nonneg (hw u d) (level_nonneg w hw a ha n (d :: u)))
      (fun d _ => mul_nonneg (hw u d) (level_nonneg w hw b hb n (d :: u))) ?_
    intro d _
    rw [mul_pow, mul_mul_mul_comm (w u d), ← pow_two]
    exact mul_le_mul_of_nonneg_left (ih (d :: u)) (sq_nonneg _)

theorem energy_sum {D : Type} [Fintype D] (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d)
    (c a b : List D → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hc : ∀ t, c t ^ 2 ≤ a t * b t) (N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑ n ∈ Finset.range N, level w n [] a ≤ A ^ 2)
    (h2 : ∑ n ∈ Finset.range N, level w n [] b ≤ B ^ 2) :
    ∑ n ∈ Finset.range N, level w n [] c ≤ A * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hA hB)
  rw [mul_pow]
  exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (fun n _ => level_nonneg w hw a ha n []) (fun n _ => level_nonneg w hw b hb n [])
    (fun n _ => level_cauchy w hw c a b ha hb hc n [])).trans
    (mul_le_mul h1 h2 (Finset.sum_nonneg fun n _ => level_nonneg w hw b hb n []) (sq_nonneg _))

theorem average_ofReal {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (w : Path V q → Digit V q → ℝ) (hw : ∀ t d, 0 ≤ w t d)
    (f : Path V q → ℝ) (hf : ∀ t, 0 ≤ f t) (n : ℕ) (u : Path V q) :
    average w (fun t => ENNReal.ofReal (f t)) n u = ENNReal.ofReal (level w n u f) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [average, level, ENNReal.ofReal_sum_of_nonneg
      (fun d _ => mul_nonneg (hw u d) (level_nonneg w hw f hf n (d :: u)))]
    exact Finset.sum_congr rfl fun d _ => by rw [ih, ENNReal.ofReal_mul (hw u d)]

end Entangled
