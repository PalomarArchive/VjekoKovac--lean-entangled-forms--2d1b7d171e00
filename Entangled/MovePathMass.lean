module

public import Entangled.MovePathBound
public import Entangled.MoveEdge

/-!
# Schur and inserted Schur estimates in the actual Gaussian cells

The interior cells have positive length, and the exterior cell contains
a half-line. The regularized Schur weights are therefore the ordinary
square roots when the box has positive size. For the signed insertions
we use the enlarged-measure bounds of §6.1.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Finset Spectral

variable {V E : Type} {n m : ℕ} {t τ : ℝ} {p : V → ℝ} {α : V → ℝ}

theorem cellMeasure_ne_zero (n m : ℕ) (hn : 0 < n) (a : Fin (m+2)) :
    cellMeasure n m a ≠ 0 := by
  rw [cellMeasure, ne_eq, Measure.restrict_eq_zero]
  by_cases ha : a = 0
  · subst a
    have hs : Ioc (n:ℝ) (n+1) ⊆ symbol n m ⁻¹' {0} := by
      intro x hx
      have hh : x ∉ Ico (-(n:ℝ)) n := fun h => hx.1.not_ge h.2.le
      simp [symbol, hh]
    exact (lt_of_lt_of_le (by rw [Real.volume_Ioc]; simp) (measure_mono hs)).ne'
  · intro h
    have hh := symbol_pair_area n m hn a a ha ha
    rw [measureReal_def, h, ENNReal.toReal_zero, zero_mul] at hh
    exact (show 0 < (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 by positivity).ne hh

theorem varianceMass_pos (n m : ℕ) (hn : 0 < n) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (i : V) (x : Fin (m+2)) :
    0 < varianceMass n m α t p i x :=
  have h := zero_lt_one.trans_le (hα i).1
  gaussianCell_positive Measure.restrict_le_self (cellMeasure_ne_zero n m hn x)
    (by positivity) (p i)

theorem direction_mass_le (n m : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (i : V) (x : Fin (m+2)) :
    |cellDirection (cellMeasure n m x) (α i) t (p i)| * varianceMass n m α t p i x ≤
      4^8 * enlargedMass n m t (p i) x := by
  rw [enlargedMass_cell]
  apply le_trans _ (gaussianCell_direction_sq (μ := cellMeasure n m x) Measure.restrict_le_self (hα i).1 (hα i).2 ht (p i))
  refine mul_le_mul_of_nonneg_right ?_ (varianceMass_nonneg n m hα ht p i x)
  generalize cellDirection _ _ _ _ = z
  nlinarith [sq_abs z, sq_nonneg (|z| - 1)]

variable [Fintype E] {G : Graph V E} {e : E}
    {U : E → Fin (m+1) × Fin (m+1) → ℂ}

namespace ShiftWeights
variable {B : ℝ} (W : ShiftWeights G e U n t p τ B)

theorem massAt_pos (hn : 0 < n) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (i : V) (a : Fin (m+2)) :
    0 < W.massAt α i a := by
  classical
  have hm := W.mass_pos
  have hw := W.left_pos a
  have hw' := W.right_pos a
  have hν := varianceMass_pos n m hn hα ht p i a
  unfold massAt Atom.reweight
  split_ifs <;> positivity

def pathKernel (a b : Fin (m+2)) := (W.F e (a,b)).re

def pathMatrix (α : V → ℝ) :=
  Atom.matrixOf (W.massAt α (G.left e)) (W.massAt α (G.right e)) W.pathKernel

theorem path_entry (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (a b : Fin (m+2)) :
    W.mass * (W.massAt α (G.left e) a * (W.massAt α (G.right e) b * |W.pathKernel a b|)) ≤
      varianceMass n m α t p (G.left e) a *
        (varianceMass n m α t p (G.right e) b * shiftEnvelope U e a b) := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (W.massAt_nonneg hα ht _ _))
    (W.massAt_nonneg hα ht _ _)) W.mass_pos.le).trans
  rw [F, Atom.change_norm _ _ _ _ _ _ W.left_pos W.right_pos W.mass_pos, massAt,
    Atom.reweight_left, Atom.reweight_right, shiftEnvelope]
  have hm := W.mass_pos
  have ha := W.left_pos a
  have hb := W.right_pos b
  exact le_of_eq (by field_simp)

end ShiftWeights

/-- Only the other endpoint needs control by enlarged mass. -/
theorem cone_path_row (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (n : ℕ) (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (v : Fin (m+2) → ℝ) (hv : ∀ y, 0 ≤ v y)
    (hν : ∀ y, v y * varianceMass n m α t p (G.right e) y ≤
      4^8 * enlargedMass n m t (p (G.right e)) y) :
    let W := coneWeights G e U n p ht hτ hU
    ∀ x, (∑ y, |W.pathKernel x y| * (v y * W.massAt α (G.right e) y)) ≤ 4^8 := by
  intro W x
  let ν (i : V) (a : Fin (m+2)) := v a * varianceMass n m α t p i a
  have hr := reference_bounds_right n (Ioc_subset_Icc_self hτ) (shiftEnvelope_bounds hU e)
    ht (p (G.left e)) (p (G.right e)) (by norm_num : (0:ℝ) ≤ 4^8) (ν (G.right e)) hν
  refine le_trans ?_ (Atom.schur_row G e ν (shiftInput U) W.left W.right W.mass
    W.left_pos W.right_pos W.mass_pos (fun a => by
      simpa only [W, coneWeights, shiftEnvelope, mul_comm (‖_‖)] using hr.2 a) x)
  apply sum_le_sum
  intro y _
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
    (mul_nonneg (hv y) (W.massAt_nonneg hα ht _ _))).trans_eq ?_
  rw [ShiftWeights.massAt, Atom.reweight_right, Atom.reweight_right]
  unfold ShiftWeights.F ν
  ring

theorem cone_path_col (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (n : ℕ) (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (z : Fin (m+2) → ℝ) (hz : ∀ x, 0 ≤ z x)
    (hν : ∀ x, z x * varianceMass n m α t p (G.left e) x ≤
      4^8 * enlargedMass n m t (p (G.left e)) x) :
    let W := coneWeights G e U n p ht hτ hU
    ∀ y, (∑ x, |W.pathKernel x y| * (z x * W.massAt α (G.left e) x)) ≤ 4^8 := by
  intro W y
  let ν (i : V) (a : Fin (m+2)) := z a * varianceMass n m α t p i a
  have hc := reference_bounds n (Ioc_subset_Icc_self hτ) (shiftEnvelope_bounds hU e)
    ht (p (G.left e)) (p (G.right e)) (by norm_num : (0:ℝ) ≤ 4^8) (ν (G.left e)) hν
  refine le_trans ?_ (Atom.schur_col G e ν (shiftInput U) W.left W.right W.mass
    W.left_pos W.right_pos W.mass_pos (fun b => by
      simpa only [W, coneWeights, shiftEnvelope, mul_comm (‖_‖)] using hc.2 b) y)
  apply sum_le_sum
  intro x _
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
    (mul_nonneg (hz x) (W.massAt_nonneg hα ht _ _))).trans_eq ?_
  rw [ShiftWeights.massAt, Atom.reweight_left, Atom.reweight_left]
  unfold ShiftWeights.F ν
  ring

end Entangled.ContinuousGrid
