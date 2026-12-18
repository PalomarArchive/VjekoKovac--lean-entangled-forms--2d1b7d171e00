module

public import Entangled.MovePathMotion
public import Entangled.MoveScalarRegular
public import Entangled.MoveScalarWindow

/-!
# Integrating the two resolvent errors over the cone

The cost is the sum of the absolute weight derivative and the absolute
mixed derivative of the weighted spectral trace. The representative
below is set to zero off the regular points. The proof uses the
almost-everywhere regularity on the shifted centre plane at almost
every scale, for any shift and velocity field.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set MeasureTheory Motion Spectral Matrix
open scoped ENNReal

variable {V E J : Type} [Fintype E] [DecidableEq V] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (rev za zb : Bool) (v : J → V) (q : Option J)
    (F : J → Fin (m+2) → Fin (m+2) → ℝ)

open Classical in
def pathError (l : ℝ) (t : ℝ) (p : V → ℝ) (d : 0 < t → Velocity t) : ℝ≥0∞ :=
  if ht : 0 < t then
    if h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)) then
      let X := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h (d ht)
      let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
      let i := if rev then G.right D.e else G.left D.e
      let j := if rev then G.left D.e else G.right D.e
      let S := if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α
      let C := massBlock (W.massAt α i) (fun k => W.massAt α (v k)) F
      let a := pathSlice n m p ht hα i (if rev then zb else za)
      let b := pathSlice n m p ht hα j (if rev then za else zb)
      let c := pathAux n m p ht hα v q X
      let R := X.movingRare i j l S C a.z b.z c.z
      ENNReal.ofReal (|deriv (fun s => R s 0) 0| + |deriv (fun s => deriv (R s) 0) 0|)
    else 0
  else 0

variable {l : ℝ} (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hF : ∀ j x y, |F j x y| ≤ 1)

include hn hl hlb hF

theorem pathError_le {t : ℝ} (ht : 0 < t) (p : V → ℝ) (d : 0 < t → Velocity t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e))) :
    D.pathError hα rev za zb v q F l t p d ≤
      ENNReal.ofReal (7 * pathCost J l) * (ENNReal.ofReal t *
        coneMotion n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e), p (G.right D.e))) := by
  have hu := shiftEnvelope_bounds D.unit D.e
  obtain ⟨_,_,_,_,hu₁,hu₂⟩ := cone_resolvent_motion G D.e D.U n p ht D.cutoff D.unit hα h (d ht)
    hn hl hlb rev za zb v q F hF
  have hp : 0 ≤ 7 * pathCost J l := by
    unfold pathCost MoveDual.cost Axis.groupSize
    positivity
  refine le_trans ?_ (mul_le_mul_right (cone_motion n (G.distinct D.e) p ht D.cutoff hu h (d ht)) _)
  rw [pathError, dite_eq_left ht, dite_eq_left h, ← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal ((add_le_add hu₁ hu₂).trans_eq (by ring))

/-- The nonnegative integrals are bounded uniformly in the chosen shift
and scaled velocity. This is the restricted support normalization. -/
theorem resolvent_cone_errors [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (Y : ℝ → V → ℝ) (d : ∀ t : ℝ, Plane → 0 < t → Velocity t) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ z, D.pathError hα rev za zb v q F l t (center L z + Y t)
      (d t z)) * ENNReal.ofReal t⁻¹) ≤ ENNReal.ofReal (7 * pathCost J l) *
        (8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  refine le_trans ?_ (mul_le_mul_right (D.motion_cost_le S hτ hm) _)
  refine integrate_motion_bound G L hL D.e n hn S D.U D.unit hS D.cutoff Y _ _ ?_
  filter_upwards [regular_shift_ae G L hL D.e n D.cutoff (shiftEnvelope_bounds D.unit D.e),
    ae_restrict_mem measurableSet_Ioi] with t hx ht
  filter_upwards [hx (Y t)] with z hz
  exact D.pathError_le hα rev za zb v q F hn hl hlb hF ht _ (d t z) hz

/-- Take the supremum in the shift at each scale, with a possibly
different scaled velocity at each point. -/
theorem resolvent_cone_errors_sup [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (d : ∀ t : ℝ, (V → ℝ) → Plane → 0 < t → Velocity t) :
    (∫⁻ t in Ioi (0:ℝ), (⨆ y : V → ℝ, ∫⁻ z, D.pathError hα rev za zb v q F l t (center L z + y)
      (d t y z)) * ENNReal.ofReal t⁻¹) ≤ ENNReal.ofReal (7 * pathCost J l) *
        (8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  refine le_trans ?_ (mul_le_mul_right (D.motion_cost_le S hτ hm) _)
  refine integrate_motion_sup G L hL D.e n hn S D.U D.unit hS D.cutoff (fun _ y => y)
    (fun t y z => D.pathError hα rev za zb v q F l t (center L z + y) (d t y z)) _ ?_
  filter_upwards [regular_shift_ae G L hL D.e n D.cutoff (shiftEnvelope_bounds D.unit D.e),
    ae_restrict_mem measurableSet_Ioi] with t hx ht y
  filter_upwards [hx y] with z hz
  exact D.pathError_le hα rev za zb v q F hn hl hlb hF ht _ (d t y z) hz

end Entangled.ContinuousGrid.WindowData
