module

public import Entangled.PlaneAdmissible
public import Entangled.PlaneScaleVelocity

/-!
# Charging only the weight derivatives

At any regular point the two chosen velocity paths lie in the domain
of the §4.3 bounds. The plane velocity cost has already been included
in the second constant. Each mixed estimate spends at most half of
the corresponding diagonal Hessian.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (r : V) (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (F : Functional V m)


structure MotionBound (A C : ℝ) : Prop where
  time : ∀ (t : ℝ) (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))
    (v : Velocity t),
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h v
    |deriv (fun s => W.M s * F (W.M s,W.w s)
      ((Reference.grid n m (W.γ s) α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p)) 0| ≤
      A * (W.M 0 * W.e)
  space : ∀ (t : ℝ) (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))
    (v : Velocity t) (i : V),
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h v
    (Reference.velocityCost L * (1+β)) *
      |deriv (fun s => W.M s * (Reference.grid n m (W.γ s) α
        (fun j => zero_lt_one.trans_le (hα j).1)).A (F (W.M s,W.w s)) t p i) 0| ≤
      (D.model r β hα F).Q (t,p) i i / 2 + C * (W.M 0 * W.e)

end Entangled.ContinuousGrid.WindowData
