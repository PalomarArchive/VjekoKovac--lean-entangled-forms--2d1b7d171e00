module

public import Entangled.PlaneIdentity
public import Entangled.PlaneIBPBalance
public import Entangled.PlaneScaleWindow
public import Entangled.PlaneColumnIntegral

/-!
# From local differential identities to the two boundary terms

The integration is on (t,z,u) with the fixed shift variable u=y/t.
The spatial derivatives integrate to zero by translating the joint
space of z and u. Only a first derivative in each weight is used.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Finset Filter
open scoped ENNReal

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (T : Model V D) {a b t : ℝ} {x : Space V}

def boundary (t : ℝ) (x : Space V) :=
  value T.L T.energy t x * shiftDensity T.β x.2

def change (t : ℝ) (x : Space V) := T.rate t x * shiftDensity T.β x.2

def flows (i : V) :=
  flux T.β (fun j => value T.L (T.current j)) T.spatial i

def divergence (p : ScaledPoint V) := (∑ i, T.flows i p.1 p.2) - T.change p.1 p.2

/-- Hessian entries including the normalizer, shift density and dt/t. -/
def weightedQ (p : ScaledPoint V) (i j : V) :=
  T.Q (point T.L p.1 p.2) i j * shiftDensity T.β p.2.2 / p.1

def integrand (p : ScaledPoint V) := Column.heat T.r T.vel (T.weightedQ p)

omit [Fintype D] in
theorem integrand_eq (p : ScaledPoint V) :
    T.integrand p = T.heat p.1 p.2 * shiftDensity T.β p.2.2 / p.1 := by
  simp only [integrand, heat, Column.heat, weightedQ, add_mul, add_div, Finset.sum_mul, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem residual (ht : 0 < t) (hβ : 0 < T.β) (h : T.Good (point T.L t x)) :
    T.integrand (t,x) - T.divergence (t,x) ≤
      T.excess t x * shiftDensity T.β x.2 / t := by
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (T.pointwise ht h) (shiftDensity_pos hβ x.2).le) ht.le
  rw [integrand_eq, sub_le_iff_le_add]
  refine hh.trans_eq ?_
  simp only [divergence, change, flows, flux, ← sum_div, ← Finset.sum_mul]
  field_simp
  ring

/-- Space-time regularity needed for the integration, separate from
the finiteness of the signed integrals. -/
structure Regularity (a b : ℝ) : Prop where
  good : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂volume, T.Good (point T.L t x)
  continuous : ContinuousOn (Function.uncurry (value T.L T.energy))
    {p : ScaledPoint V | 0 < p.1}
  ac : ∀ x : Space V, AbsolutelyContinuousOnInterval (fun t => value T.L T.energy t x) a b
  localLip : ∀ i t, 0 < t → LocallyLipschitz (value T.L (T.current i) t)

/-- These conditions are for the unbounded spatial domain even though
the input tables are finite. The signed heat integrand is allowed. -/
structure FiniteWindow (a b : ℝ) : Prop where
  time : Integrable (Function.uncurry T.change) ((volume.restrict (Ioc a b)).prod volume)
  currents : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc a b),
    Integrable (fun x => value T.L (T.current i) t x * shiftDensity T.β x.2)
  space : ∀ i, Integrable (Function.uncurry (T.flows i)) ((volume.restrict (Ioc a b)).prod volume)
  heat : Integrable T.integrand ((volume.restrict (Ioc a b)).prod volume)

omit [Fintype D] in
theorem FiniteWindow.div_integrable {T : Model V D} (h : T.FiniteWindow a b) :
    Integrable T.divergence ((volume.restrict (Ioc a b)).prod volume) :=
  (integrable_finsetSum univ (fun i _ => h.space i)).sub h.time

omit [Fintype D] in
theorem balance (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < T.β)
    (hr : T.Regularity a b) (hf : T.FiniteWindow a b)
    (hia : Integrable (T.boundary a)) (hib : Integrable (T.boundary b)) :
    (∫ p, T.divergence p ∂(volume.restrict (Ioc a b)).prod volume) =
      (∫ x, T.boundary a x) - ∫ x, T.boundary b x := by
  refine integral_plane_balance a b T.β ha hab hβ T.boundary T.change
    (fun i => value T.L (T.current i)) T.spatial (fun t i => t • T.field i)
    hia hib hf.time ?_ ?_ ?_ hf.space ?_
  · exact ae_of_all _ fun x => by
      simpa only [boundary, mul_comm] using (hr.ac x).const_mul (shiftDensity T.β x.2)
  · exact hr.continuous.mul (((shiftDensity_locallyLipschitz T.β).continuous.comp
      continuous_snd.snd).continuousOn)
  · filter_upwards [hr.good] with t ht
    filter_upwards [ht] with x hx
    exact (T.rate_hasDerivAt hx).mul_const _
  intro i
  filter_upwards [hr.good, hf.currents i, ae_restrict_mem measurableSet_Ioc] with t ht hi hpos
  exact ⟨hr.localLip i t (ha.trans hpos.1), hi, ht.mono fun _ hx => T.space_hasDerivAt hx i⟩

end Entangled.ContinuousGrid.Transport.Model
