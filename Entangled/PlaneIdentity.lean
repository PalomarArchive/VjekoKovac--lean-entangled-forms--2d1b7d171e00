module

public import Entangled.PlaneTransport
public import Entangled.PlaneColumn

/-!
# Pointwise differential inequality on the centre plane

The velocity of the Gaussian shift becomes a multiplication by uᵢ.
It will cancel the derivative of the shift density under the spatial
integration by parts. The exact two weight-only errors are kept visible.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport
open MeasureTheory Set Finset Filter
open scoped Topology

/-- All dependence on the first state is frozen when the reference
Gaussian parameters vary. The field is independent of the centre. -/
structure Model (V D : Type) where
  L : Forms V
  r : V
  β : ℝ
  field : V → Plane
  R : State V → Reference V D
  E : State V → (V → D → ℝ) → ℝ
  M : State V → ℝ

namespace Model
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (T : Model V D) {t : ℝ} {x : Space V}

def vel (i j : V) := T.L j (T.field i) - if i = j then T.β else 0

def energy : Observable V := fun z =>
  T.M z.1 * T.E z.1 ((T.R z.1).mass z.2.1 z.2.2)

def current (i : V) : Observable V := fun z =>
  T.M z.1 * (T.R z.1).A (T.E z.1) z.2.1 z.2.2 i

def P (a : State V) (i : V) := T.M a * (T.R a).P (T.E a) a.1 a.2 i

def Q (a : State V) (i j : V) := T.M a * (T.R a).Q (T.E a) a.1 a.2 i j

def spaceVector (t : ℝ) (i : V) : State V := (0, t • T.vel i)

def spatial (i : V) (t : ℝ) (x : Space V) :=
  let a := point T.L t x
  alongWeight (T.current i) a (T.spaceVector t i) +
    alongMass (T.current i) a (T.spaceVector t i)

def rate (t : ℝ) (x : Space V) := deriv (fun s => value T.L T.energy s x) t

def heat (t : ℝ) (x : Space V) :=
  Column.heat T.r T.vel (T.Q (point T.L t x))

def excess (t : ℝ) (x : Space V) :=
  let a := point T.L t x
  |alongWeight T.energy a (t,t • x.2)| +
    ∑ i, max (|alongWeight (T.current i) a (T.spaceVector t i)| - T.Q a i i / 2) 0

/-- Local hypotheses for a functional supported on a star. The last
three conditions also allow inactive vertices with zero P and Q. -/
structure Good (a : State V) : Prop where
  energy : DifferentiableAt ℝ T.energy (a,a)
  current : ∀ i, DifferentiableAt ℝ (T.current i) (a,a)
  smooth : ∀ᶠ X in 𝓝 ((T.R a).mass a.1 a.2), DifferentiableAt ℝ (T.E a) X
  second : DifferentiableAt ℝ (fderiv ℝ (T.E a)) ((T.R a).mass a.1 a.2)
  diagonal : ∀ i, 0 ≤ (T.vel i i - 1) * T.Q a i i
  row : ∀ i, i ≠ T.r → (T.vel T.r i + T.vel i T.r) * T.Q a T.r i = 0
  matchP : ∀ i, T.vel i i * T.P a i = (T.R a).α i * T.P a i

theorem time_identity (ht : 0 < t) (h : T.Good (point T.L t x)) :
    let a := point T.L t x
    t * T.rate t x =
      alongWeight T.energy a (t,t • x.2) + (∑ i, (T.R a).α i * T.P a i) +
        ∑ i, x.2 i * value T.L (T.current i) t x := by
  intro a
  rw [rate, time_scaled h.energy, add_assoc]
  exact congrArg (_ + ·) (frozen_time (T.R a) (T.E a) (T.M a) a.2 x.2 ht h.energy (fun _ => rfl)
    h.smooth.self_of_nhds)

theorem space_identity (ht : 0 < t) (h : T.Good (point T.L t x)) (i : V) :
    let a := point T.L t x
    T.spatial i t x =
      alongWeight (T.current i) a (T.spaceVector t i) +
        ((∑ j, T.vel i j * T.Q a i j) + (T.R a).α i * T.P a i) := by
  intro a
  rw [← h.matchP i]
  exact congrArg (_ + ·) (frozen_space (T.R a) (T.E a) (T.M a) a.2 (T.vel i) ht i
    (h.current i) (fun _ => rfl) h.second)

omit [Fintype D] in
theorem space_hasDerivAt (h : T.Good (point T.L t x)) (i : V) :
    HasDerivAt (fun s : ℝ => value T.L (T.current i) t
      (x + s • (t • T.field i, -T.β • Pi.single i 1))) (T.spatial i t x) 0 :=
  space_deriv (h.current i) (T.field i) T.β i

omit [Fintype D] in
theorem rate_hasDerivAt (h : T.Good (point T.L t x)) :
    HasDerivAt (fun s => value T.L T.energy s x) (T.rate t x) t :=
  (time_deriv h.energy).differentiableAt.hasDerivAt

/-- The P terms and the mixed row-column terms cancel. Exactly half
of each diagonal Hessian remains available for the column estimates. -/
theorem pointwise (ht : 0 < t) (h : T.Good (point T.L t x)) :
    T.heat t x ≤
      (∑ i, (T.spatial i t x + x.2 i * value T.L (T.current i) t x)) -
        t * T.rate t x + T.excess t x := by
  let a := point T.L t x
  have hs : ∀ i, T.Q a i T.r = T.Q a T.r i := fun i =>
    congrArg (T.M a * ·) ((T.R a).Q_symmetric (T.E a) a.2 h.smooth h.second i T.r)
  refine (Column.heat_le T.r T.vel (T.Q a) hs h.row h.diagonal).trans ?_
  have h₀ := le_abs_self (alongWeight T.energy a (t,t • x.2))
  have h₁ : ∑ i, (-(alongWeight (T.current i) a (T.spaceVector t i)) - T.Q a i i / 2) ≤
      ∑ i, max (|alongWeight (T.current i) a (T.spaceVector t i)| - T.Q a i i / 2) 0 :=
    sum_le_sum fun i _ => (sub_le_sub (neg_le_abs _) le_rfl).trans (le_max_left _ _)
  rw [sum_sub_distrib, sum_neg_distrib, ← sum_div] at h₁
  rw [T.time_identity ht h, sum_add_distrib, excess]
  simp only [T.space_identity ht h, sum_add_distrib]
  dsimp only [a] at h₀ h₁ ⊢
  linarith only [h₀,h₁]

end Model
end Entangled.ContinuousGrid.Transport
