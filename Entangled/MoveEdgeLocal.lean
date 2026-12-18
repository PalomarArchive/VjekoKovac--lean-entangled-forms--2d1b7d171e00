module

public import Entangled.MoveEdge

/-!
# Comparing one weighted edge with its reference measure

Each endpoint change contributes an excess term only when that vertex
is an endpoint of the distinguished edge. The term multiplied by τ is
an unweighted square integral of the original input.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset
open scoped ENNReal

variable {V E : Type} [Fintype E] {n m : ℕ} {t τ : ℝ} {p : V → ℝ} {α : V → ℝ}
    {G : Graph V E} {e : E} {U : E → Fin (m+1) × Fin (m+1) → ℂ}

/-- The square integral on the original probability spaces. -/
def varianceHS (G : Graph V E) (f : E) (n : ℕ) (α : V → ℝ) (t : ℝ) (p : V → ℝ)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) : ℝ :=
  ∑ x, varianceMass n m α t p (G.left f) x * ∑ y,
    varianceMass n m α t p (G.right f) y * ‖shiftInput U f (x,y)‖ ^ 2

theorem varianceHS_nonneg (G : Graph V E) (f : E) (n : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) :
    0 ≤ varianceHS G f n α t p U :=
  sum_nonneg fun _ _ => mul_nonneg (varianceMass_nonneg n m hα ht p _ _)
    (sum_nonneg fun _ _ => mul_nonneg (varianceMass_nonneg n m hα ht p _ _) (sq_nonneg _))

theorem varianceHS_le (G : Graph V E) (f : E) (n : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (hU : ∀ i x, ‖U i x‖ ≤ 1) :
    varianceHS G f n α t p U ≤ 1 := by
  refine le_trans ?_ (varianceMass_sum n m hα ht p (G.left f)).le
  refine sum_le_sum fun x _ => mul_le_of_le_one_right (varianceMass_nonneg n m hα ht p _ _) ?_
  refine le_trans ?_ (varianceMass_sum n m hα ht p (G.right f)).le
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (varianceMass_nonneg n m hα ht p _ _)
    (pow_le_one₀ (norm_nonneg _) (shiftInput_bound hU f _))

namespace ShiftWeights

variable {B : ℝ} (W : ShiftWeights G e U n t p τ B)

open Classical in
/-- The excess of the changed endpoint weight over its floor, measured
against the original variance. It vanishes on unchanged vertices. -/
def excessAt (α : V → ℝ) (i : V) : ℝ :=
  if i = G.left e then
    ∑ x, varianceMass n m α t p i x * (W.left x - τ/2)
  else if i = G.right e then
    ∑ x, varianceMass n m α t p i x * (W.right x - τ/2)
  else 0

/-- A nonnegative test with bound R pays R times the weight excess. -/
theorem test_change (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (i : V) {R : ℝ} (Y : Fin (m+2) → ℝ) (hY : ∀ a, Y a ∈ Icc 0 R) :
    W.mass * (∑ a, W.massAt α i a * Y a) ≤ R * W.excessAt α i +
      W.mass * (∑ a, varianceMass n m α t p i a * Y a) := by
  have hd (v w y : ℝ) (hv : 0 ≤ v) (hw : τ/2 ≤ w) (hy : y ∈ Icc 0 R) :
      W.mass * (v * w / W.mass * y) ≤ R * (v * (w - τ/2)) + W.mass * (v * y) := by
    calc
      _ = y * (v * (w - τ/2)) + τ/2 * (v * y) := by
        have := W.mass_pos
        field_simp
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hy.2 (mul_nonneg hv (sub_nonneg.mpr hw)))
        (mul_le_mul_of_nonneg_right ((half_le_self W.cutoff.le).trans W.mass_min)
          (mul_nonneg hv hy.1))
  by_cases hi : i = G.left e
  · subst i
    rw [excessAt, ite_eq_left rfl]
    simp_rw [massAt, Atom.reweight_left, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum fun a _ => hd _ _ _ (varianceMass_nonneg n m hα ht p _ _)
      (W.left_min a) (hY a)
  by_cases hj : i = G.right e
  · subst i
    rw [excessAt, ite_eq_right hi, ite_eq_left rfl]
    simp_rw [massAt, Atom.reweight_right, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum fun a _ => hd _ _ _ (varianceMass_nonneg n m hα ht p _ _)
      (W.right_min a) (hY a)
  simp_rw [excessAt, ite_eq_right hi, ite_eq_right hj, mul_zero, zero_add, massAt,
    Atom.reweight_other _ _ _ _ _ _ hi hj]
  exact le_rfl

/-- The local Hilbert–Schmidt comparison of §4.3. We can retain the square
of the original input instead of replacing it by its support indicator. -/
theorem edgeHS_local (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (f : E)
    {C : ℝ} (hc : (∑ y, W.massAt α (G.right f) y) ≤ C)
    (J : Fin (m+2) → Fin (m+2) → ℝ) (hJ : ∀ x y, |J x y| ≤ ‖shiftInput U f (x,y)‖) :
    W.mass * W.edgeHS α f J ≤
      ((W.mass - τ) + C * W.excessAt α (G.left f) + W.excessAt α (G.right f)) +
        τ * varianceHS G f n α t p U := by
  let i := G.left f
  let j := G.right f
  let ν := varianceMass n m α t p
  let F (x y) := ‖shiftInput U f (x,y)‖ ^ 2
  have hF (x y) : F x y ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (shiftInput_bound hU f _)⟩
  let Y (x) := ∑ y, W.massAt α j y * F x y
  have hY (x) : Y x ∈ Icc 0 C := by
    refine ⟨sum_nonneg fun y _ => mul_nonneg (W.massAt_nonneg hα ht _ _) (hF x y).1, ?_⟩
    exact (sum_le_sum fun y _ => mul_le_of_le_one_right (W.massAt_nonneg hα ht _ _)
      (hF x y).2).trans hc
  have hcol : W.mass * (∑ x, ν i x * Y x) ≤ W.excessAt α j +
      W.mass * varianceHS G f n α t p U := by
    calc
      _ ≤ ∑ x, ν i x * (1 * W.excessAt α j +
            W.mass * ∑ y, ν j y * F x y) := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro x _
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (W.test_change hα ht j (F x) (hF x))
            (varianceMass_nonneg n m hα ht p _ _)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ν, varianceMass_sum n m hα ht,
            one_mul]
          unfold varianceHS
          rw [Finset.mul_sum _ _ W.mass]
          congr 1
          exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have horig : W.mass * varianceHS G f n α t p U ≤
      W.mass - τ + τ * varianceHS G f n α t p U := by
    have hu := varianceHS_le G f n hα ht p hU
    nlinarith only [mul_le_of_le_one_right (sub_nonneg.mpr W.mass_min) hu]
  rw [W.edgeHS_eq hα ht]
  calc
    _ ≤ W.mass * (∑ x, W.massAt α i x * Y x) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (W.massAt_nonneg hα ht _ _)) (W.massAt_nonneg hα ht _ _))
        W.mass_pos.le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hJ x y) 2
    _ ≤ C * W.excessAt α i + W.mass * (∑ x, ν i x * Y x) := W.test_change hα ht i Y hY
    _ ≤ C * W.excessAt α i + (W.excessAt α j + W.mass * varianceHS G f n α t p U) :=
      add_le_add_right hcol _
    _ ≤ _ := by
      unfold i j
      linarith only [horig]

end ShiftWeights

end Entangled.ContinuousGrid
