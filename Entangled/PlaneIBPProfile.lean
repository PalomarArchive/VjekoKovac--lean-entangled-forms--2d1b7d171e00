module

public import Entangled.PlaneModel
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of directional derivatives in the scaled coordinates

The partial differential of a scalar function on the finite state
space is Borel measurable, even at points where it has the default
value zero. For the time derivative, we clip times away from zero
outside the window before taking a derivative with parameters.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transport
open scoped Topology

variable {V D : Type} [Fintype V] {a : ℝ}

/-- The values at nonpositive times do not affect a scaled window. -/
theorem scaled_aesm_of_continuous {F : ScaledPoint V → ℝ} (ha : 0 < a) (b : ℝ)
    (hF : ContinuousOn F {p : ScaledPoint V | 0 < p.1}) :
    AEStronglyMeasurable F (scaledBase V a b) := by
  classical
  let U := {p : ScaledPoint V | 0 < p.1}
  have hm : MeasurableSet U := measurableSet_lt measurable_const measurable_fst
  have hc : Measurable (U.piecewise F (fun _ => 0)) :=
    hF.measurable_piecewise continuousOn_const hm
  refine hc.aestronglyMeasurable.congr ?_
  filter_upwards [scaledBase_pos ha b] with p hp
  exact U.piecewise_eq_of_mem F (fun _ => 0) hp

theorem scaled_deriv_aesm {F : ℝ → Space V → ℝ} (ha : 0 < a) (b : ℝ)
    (hF : ContinuousOn (Function.uncurry F) {p : ScaledPoint V | 0 < p.1}) :
    AEStronglyMeasurable (fun p : ScaledPoint V => deriv (fun s => F s p.2) p.1)
      (scaledBase V a b) := by
  let T (x : Space V) (t : ℝ) := F (max t (a/2)) x
  have hc : Continuous (Function.uncurry T) := by
    refine hF.comp_continuous (f := fun p : Space V × ℝ => (max p.2 (a/2),p.1)) ?_ ?_
    · fun_prop
    · exact fun _ => lt_of_lt_of_le (half_pos ha) (le_max_right _ _)
  have hm := (measurable_deriv_with_param hc).comp
    (measurable_swap (α := ℝ) (β := Space V))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂volume.restrict (Ioc a b), a < t from
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1)] with p hp
  change deriv (T p.2) p.1 = deriv (fun s => F s p.2) p.1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds ((half_lt_self ha).trans hp)] with s hs
  exact congrArg (fun y => F y p.2) (max_eq_left hs.le)

namespace Transport.Model

variable [DecidableEq V] (T : Model V D)

/-- Each spatial vector is t times a constant vector. Thus only
evaluations of the differential on fixed directions are needed. -/
theorem spatial_measurable (i : V) : Measurable (Function.uncurry (T.spatial i)) := by
  let d : State V := (0,T.vel i)
  let q (p : ScaledPoint V) := (point T.L p.1 p.2, point T.L p.1 p.2)
  have hq : Measurable q := (point_C1 T.L).continuous.measurable.prodMk
    (point_C1 T.L).continuous.measurable
  have hm (v : State V × State V) : Measurable (fun p => fderiv ℝ (T.current i) (q p) v) :=
    (measurable_fderiv_apply_const ℝ (T.current i) v).comp hq
  have he (t : ℝ) : T.spaceVector t i = t • d := by simp [d, spaceVector, Prod.smul_mk]
  have hw (t : ℝ) : (t • d, (0 : State V)) = t • (d,(0 : State V)) := by simp [Prod.smul_mk]
  have hv (t : ℝ) : ((0 : State V),t • d) = t • ((0 : State V),d) := by simp [Prod.smul_mk]
  change Measurable (fun p : ScaledPoint V => T.spatial i p.1 p.2)
  simp only [spatial, alongWeight, alongMass, he, hw, hv, map_smul, smul_eq_mul]
  exact (measurable_fst.mul (hm (d,0))).add (measurable_fst.mul (hm (0,d)))

end Transport.Model
end Entangled.ContinuousGrid
