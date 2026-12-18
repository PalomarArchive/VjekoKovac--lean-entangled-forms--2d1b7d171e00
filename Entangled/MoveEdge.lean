module

public import Entangled.EnlargedCells
public import Entangled.ShiftBudget

/-!
# Size at an arbitrary edge for the moving endpoint measures

The local estimate in §4.3 is uniform in the variance multipliers.
The Hilbert–Schmidt comparison charges the excess above the two floors
and keeps a single copy of the cutoff on the original edge integral.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset
open scoped ENNReal

variable {V E : Type} {n m : ℕ} {t τ : ℝ} {p : V → ℝ} {α : V → ℝ}

/-- The reference masses in §4.3, with independent choices of variances. -/
def varianceMass (n m : ℕ) (α : V → ℝ) (t : ℝ) (p : V → ℝ) (i : V) (x : Fin (m+2)) :=
  gaussianCell (cellMeasure n m x) (α i * t^2) (p i)

theorem varianceMass_fibre (n m : ℕ) (α : V → ℝ) (t : ℝ) (p : V → ℝ)
    (i : V) (x : Fin (m+2)) :
    varianceMass n m α t p i x = ∫ u, fibre n m (Heat.g (α i * t^2)) (p i) x u := by
  rw [fibre, integral_indicator (symbol_measurable n m (measurableSet_singleton x))]
  rfl

theorem varianceMass_nonneg (n m : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (i : V) (x : Fin (m+2)) :
    0 ≤ varianceMass n m α t p i x := by
  have ha := zero_lt_one.trans_le (hα i).1
  exact integral_nonneg fun u => (Heat.g_pos (by positivity) (u-p i)).le

theorem varianceMass_sum (n m : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (i : V) :
    ∑ x, varianceMass n m α t p i x = 1 := by
  have ha := zero_lt_one.trans_le (hα i).1
  have hs : 0 < α i * t^2 := by positivity
  simp_rw [varianceMass_fibre]
  exact (sum_fibre n m (Heat.g_integrable hs) (p i)).trans (Heat.g_mass hs)

theorem varianceMass_le_enlarged (n m : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (i : V) (x : Fin (m+2)) :
    varianceMass n m α t p i x ≤ 4^8 * enlargedMass n m t (p i) x := by
  rw [enlargedMass_cell]
  exact gaussianCell_le_enlarged Measure.restrict_le_self (hα i).1 (hα i).2 ht (p i)

theorem varianceMass_two (n m : ℕ) (t : ℝ) (p : V → ℝ) :
    varianceMass n m (fun _ => 2) t p = shiftReference n m t p := by
  funext i a
  exact (shiftMass_cell n m t _ _).symm

variable [Fintype E] {G : Graph V E} {e : E}
    {U : E → Fin (m+1) × Fin (m+1) → ℂ}

namespace ShiftWeights
variable {B : ℝ} (W : ShiftWeights G e U n t p τ B)

/-- A variance change in the reference Gaussians leaves the cone weights fixed. -/
def massAt (α : V → ℝ) :=
  Atom.reweight G e (varianceMass n m α t p) W.left W.right W.mass

theorem massAt_two : W.massAt (fun _ => 2) = W.μ := by
  rw [massAt, varianceMass_two]
  rfl

theorem massAt_nonneg (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (i : V) (a : Fin (m+2)) : 0 ≤ W.massAt α i a :=
  Atom.reweight_nonneg _ _ _ _ _ _ (varianceMass_nonneg n m hα ht p)
    W.left_pos W.right_pos W.mass_pos _ _

open Classical in
/-- Only the distinguished edge is rescaled in the bounded-kernel test. -/
def boundedAt (K : ℝ) (f : E) (x y : Fin (m+2)) : ℝ :=
  if f = e then (W.F f (x,y)).re / K else (W.F f (x,y)).re

theorem boundedAt_le {K : ℝ} (hK : 4/τ^2 ≤ K) (f : E) (x y : Fin (m+2)) :
    |W.boundedAt K f x y| ≤ ‖shiftInput U f (x,y)‖ := by
  classical
  by_cases h : f = e
  · subst f
    have hτ := W.cutoff
    have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
    rw [boundedAt, ite_eq_left rfl, abs_div, abs_of_pos hk, div_le_iff₀ hk]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [F, Atom.change_norm _ _ _ _ _ _ W.left_pos W.right_pos W.mass_pos]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hmin := mul_le_mul (W.left_min x) (W.right_min y) (by positivity) (W.left_pos _).le
    apply le_trans _ hK
    rw [div_le_div_iff₀ (mul_pos (W.left_pos _) (W.right_pos _)) (by positivity)]
    nlinarith only [hmin, mul_le_mul_of_nonneg_right W.mass_max (sq_nonneg τ)]
  · rw [boundedAt, ite_eq_right h, F, Atom.change_other _ _ _ _ _ _ h]
    exact Complex.abs_re_le_norm _

/-- Squared Hilbert–Schmidt norm in the normalized cell basis. -/
def edgeHS (α : V → ℝ) (f : E) (K : Fin (m+2) → Fin (m+2) → ℝ) : ℝ :=
  Spectral.energy (Atom.matrixOf (W.massAt α (G.left f)) (W.massAt α (G.right f)) K)

theorem edgeHS_eq (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (f : E) (K : Fin (m+2) → Fin (m+2) → ℝ) :
    W.edgeHS α f K =
      ∑ x, W.massAt α (G.left f) x * ∑ y, W.massAt α (G.right f) y * K x y ^ 2 := by
  unfold edgeHS Spectral.energy
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Atom.matrixOf, Matrix.of_apply, mul_pow, mul_pow, Real.sq_sqrt (W.massAt_nonneg hα ht _ _),
    Real.sq_sqrt (W.massAt_nonneg hα ht _ _)]
  ring

end ShiftWeights

theorem cone_massAt_total (G : Graph V E) (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (i : V) :
    (∑ x, (coneWeights G e U n p ht hτ hU).massAt α i x) ≤ 4^8 := by
  let W := coneWeights G e U n p ht hτ hU
  have hu := shiftEnvelope_bounds hU e
  have hc : τ ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hτ
  have hp := reference_bounds n hc hu ht (p (G.left e)) (p (G.right e))
    (by positivity : 0 ≤ (4:ℝ)^8) _ (varianceMass_le_enlarged n m hα ht p (G.left e))
  have hq := reference_bounds_right n hc hu ht (p (G.left e)) (p (G.right e))
    (by positivity : 0 ≤ (4:ℝ)^8) _ (varianceMass_le_enlarged n m hα ht p (G.right e))
  exact Atom.mass_reweight G e _ W.left W.right W.mass W.mass_pos
    (fun j => (varianceMass_sum n m hα ht p j).trans_le (by norm_num : (1:ℝ) ≤ 4^8))
    hp.1 hq.1 i

end Entangled.ContinuousGrid
