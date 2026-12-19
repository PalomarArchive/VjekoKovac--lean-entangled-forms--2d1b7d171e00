module

public import Entangled.PlaneIBPAC
public import Entangled.PlaneBalance

/-!
# Differentiating the integrated energy of a model

This gives the local absolute continuity in §6.2 in addition to the
balance over the whole window. The assumptions on the time derivative
are exactly the time part of FiniteWindow. A boundary integral is needed
only at the left endpoint.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Filter
open scoped Topology

variable {V D : Type} [Fintype V] [DecidableEq V]
    (T : Model V D) {a b : ℝ}

theorem integral_boundary_ac (ha : 0 < a) (hab : a ≤ b) (hr : T.Regularity a b)
    (htime : Integrable (Function.uncurry T.change) (scaledBase V a b))
    (hia : Integrable (T.boundary a)) :
    (∀ c ∈ Icc a b, Integrable (T.boundary c)) ∧
    AbsolutelyContinuousOnInterval (fun t => ∫ x, T.boundary t x) a b ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s => ∫ x, T.boundary s x) (∫ x, T.change t x) t) := by
  let f (t : ℝ) (x : Space V) := T.boundary (max t (a/2)) x
  have he (t : ℝ) (ht : a ≤ t) : f t = T.boundary t := by
    unfold f
    rw [max_eq_left ((half_lt_self ha).le.trans ht)]
  have he' (t : ℝ) (ht : a ≤ t) (x : Space V) :
      (fun s => f s x) =ᶠ[𝓝 t] (fun s => T.boundary s x) := by
    filter_upwards [lt_mem_nhds ((half_lt_self ha).trans_le ht)] with s hs
    exact congrArg (fun y => T.boundary y x) (max_eq_left hs.le)
  have hc : ContinuousOn (Function.uncurry T.boundary) {p : ScaledPoint V | 0 < p.1} :=
    hr.continuous.mul (((shiftDensity_locallyLipschitz T.β).continuous.comp
      continuous_snd.snd).continuousOn)
  have hm : Continuous (Function.uncurry f) :=
    hc.comp_continuous (f := fun p : ScaledPoint V => (max p.1 (a/2),p.2))
      (by fun_prop) (fun _ => lt_of_lt_of_le (half_pos ha) (le_max_right _ _))
  have hac (x : Space V) : AbsolutelyContinuousOnInterval (fun t => T.boundary t x) a b := by
    simpa only [boundary, mul_comm] using (hr.ac x).const_mul (shiftDensity T.β x.2)
  refine integral_time_regular hab T.boundary T.change hia htime (ae_of_all _ hac) ?_
  have hfa : ∀ᵐ x ∂volume, AbsolutelyContinuousOnInterval (fun t => f t x) a b :=
    ae_of_all _ fun x => (hac x).congr fun t ht =>
      (congrFun (he t ((uIcc_of_le hab) ▸ ht).1) x).symm
  have hd : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂volume,
      HasDerivAt (fun s => f s x) (T.change t x) t := by
    filter_upwards [hr.good, ae_restrict_mem measurableSet_Ioc] with t hs ht
    filter_upwards [hs] with x hx
    exact ((T.rate_hasDerivAt hx).mul_const (shiftDensity T.β x.2)).congr_of_eventuallyEq
      (he' t ht.1.le x)
  filter_upwards [derivative_time_swap hab f T.change htime.aemeasurable hfa hm.measurable hd]
    with x hx
  filter_upwards [hx, ae_restrict_mem measurableSet_Ioc] with t hs ht
  exact hs.congr_of_eventuallyEq (he' t ht.1.le x).symm

end Entangled.ContinuousGrid.Transport.Model
