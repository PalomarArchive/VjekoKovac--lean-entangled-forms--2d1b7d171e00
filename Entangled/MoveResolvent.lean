module

public import Entangled.MoveResolventScale
public import Entangled.MoveResolventWeights

/-!
# §4.3 for the resolvent trace

The weight derivatives here act on the original spectral functional,
including its factor M. Measure derivatives act on exactly one of the
three measure groups by taking zero directions in the other two.
The estimates also allow all three directions simultaneously.
-/

@[expose] public noncomputable section
namespace Entangled
open Spectral Spectral.MoveDual Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace Spectral.MoveDual
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def density (z : I → ℝ) (u : ℝ) (i : I) := 1 + u * z i

omit [Fintype I] [DecidableEq I] in
theorem density_deriv (z : I → ℝ) (i : I) :
    HasDerivAt (fun u => density z u i) (z i) 0 := by
  simpa [density] using ((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_add 1

omit [DecidableEq I] in
theorem density_pos (z : I → ℝ) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 < density z u i :=
  eventually_all.mpr fun i => continuousAt_const.eventually_lt
    (density_deriv z i).continuousAt (by simp [density])

theorem measure_unit_near (l : ℝ) (S : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (z : I → ℝ) (v : J → ℝ) (hu : IsUnit (normal l S a b)) :
    ∀ᶠ u in 𝓝 (0:ℝ), IsUnit (normal l S (a * density z u) (b / density v u)) := by
  have ha (i : I) : HasDerivAt (fun u => (a * density z u) i) ((a*z) i) 0 :=
    (density_deriv z i).const_mul _
  have hb (j : J) : HasDerivAt (fun u => (b / density v u) j) ((-(b*v)) j) 0 := by
    simpa [density, Pi.div_def] using
      ((hasDerivAt_const (0:ℝ) (b j)).div (density_deriv v j) (by simp [density]))
  have hu' : IsUnit (normal l S (a * density z 0) (b / density v 0)) := by
    have h₀ (f : I → ℝ) : density f 0 = 1 := funext fun _ => by simp [density]
    have h₁ (f : J → ℝ) : density f 0 = 1 := funext fun _ => by simp [density]
    simpa [h₀, h₁] using hu
  have hd := d_normal l S (a := fun u => a * density z u) (b := fun u => b / density v u)
    ha hb
  exact hd.continuousAt (Units.isOpen.mem_nhds hu')

end Spectral.MoveDual

namespace Motion.Weights
variable {V D K : Type} [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {ν : V → D → ℝ} {τ L N l B : ℝ} (W : Weights V D ν τ)
    (i j : V) (l : ℝ) (S : Matrix D D ℝ) (C : Matrix D K ℝ)

/-- The weighted trace in orthonormal coordinates. S and C already
contain square roots of their base measures. The ratios in scaledEdge and
scaledBlock update those factors together with the distinguished kernel. -/
def movingRare (z v : D → ℝ) (d : K → ℝ) (t u : ℝ) :=
  W.M t * rarePotential l
    (scaledEdge S (W.inverseRatio i t) (W.directRatio j t) (density z u) (density v u))
    (scaledBlock C (W.M t / W.M 0) (W.inverseRatio i t) (density z u) (density d u))

theorem movingRare_eq (ht : small l Sᵀ) (z v : D → ℝ) (d : K → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), W.movingRare i j l S C z v d t =ᶠ[𝓝 0]
      W.resolventMeasure i j l S C z v d t := by
  have hw (k : V) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < W.w t k x :=
    eventually_all.mpr fun x =>
      continuousAt_const.eventually_lt (W.diffw k x).continuousAt (W.wpos _ _)
  filter_upwards [W.unit_near i j l S ht, hw i, hw j,
      continuousAt_const.eventually_lt W.diffM.continuousAt W.pos] with t hu hi hj hM
  filter_upwards [measure_unit_near l S _ _ z v hu, density_pos z, density_pos v,
    density_pos d] with u hu' hz hv hd
  have he := scale l S C (div_pos hM W.pos) (a := W.inverseRatio i t)
    (b := W.directRatio j t) (fun x => div_pos (W.wpos i x) (hi x))
    (fun x => div_pos (hj x) (W.wpos j x)) hz hv hd hu'
  have hf := congrArg (fun r => W.M 0 * r) he
  rw [← mul_assoc, mul_div_cancel₀ _ W.pos.ne'] at hf
  exact hf

theorem movingRare_deriv (h : small l S) (ht : small l Sᵀ) (z v : D → ℝ) (d : K → ℝ) :
    HasDerivAt (fun t => W.movingRare i j l S C z v d t 0)
      (W.M 0 * velocity l S C (-W.logDot i) (W.logDot j)) 0 := by
  refine (W.resolvent_deriv i j l S C h ht z v d).congr_of_eventuallyEq ?_
  filter_upwards [W.movingRare_eq i j l S C ht z v d] with t he
  exact he.eq_of_nhds

theorem movingRare_mixed_deriv (h : small l S) (ht : small l Sᵀ) (z v : D → ℝ) (d : K → ℝ) :
    HasDerivAt (fun t => deriv (W.movingRare i j l S C z v d t) 0)
      (W.M 0 * mixedVelocity l S C (-W.logDot i) (W.logDot j) z v d) 0 := by
  refine (W.resolvent_mixed_deriv i j l S C h ht z v d).congr_of_eventuallyEq ?_
  filter_upwards [W.movingRare_eq i j l S C ht z v d] with t he
  exact he.deriv_eq

variable {i j l S C} (U : Slice ν i L) (T : Slice ν j L) (c : Axis K N W.e)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (h : small l S) (ht : small l Sᵀ)
    (hp : MovePath l S C U.z T.z (W.radius U) (W.radius T) c.r B)
include hB hl h ht hp

theorem movingRare_bound :
    |deriv (fun t => W.movingRare i j l S C U.z T.z c.z t 0) 0| ≤
      W.M 0 * (cost l B (2*L) (2*L) N * W.e) := by
  rw [(W.movingRare_deriv i j l S C h ht U.z T.z c.z).deriv,
    ← (W.resolvent_deriv i j l S C h ht U.z T.z c.z).deriv]
  exact W.resolvent_bound U T c hB hl h ht hp

theorem movingRare_mixed_bound :
    |deriv (fun t => deriv (W.movingRare i j l S C U.z T.z c.z t) 0) 0| ≤
      W.M 0 * (6 * cost l B (2*L) (2*L) N * W.e) := by
  rw [(W.movingRare_mixed_deriv i j l S C h ht U.z T.z c.z).deriv,
    ← (W.resolvent_mixed_deriv i j l S C h ht U.z T.z c.z).deriv]
  exact W.resolvent_mixed_bound U T c hB hl h ht hp

end Motion.Weights
end Entangled
