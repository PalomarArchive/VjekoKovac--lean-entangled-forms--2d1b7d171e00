module

public import Entangled.PlaneMotion
public import Entangled.MoveTraceWindow

/-!
# From a trace test to a bound on a weight derivative

The time variation has the cost obtained by taking zero as the
coefficient of the mixed derivative. The spatial estimate absorbs
one half of the weighted diagonal before the shift integration.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Set ContinuousGrid

variable {V D I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype D] [DecidableEq V] {ν : V → D → ℝ} {τ δ H t k : ℝ} {W : Weights V D ν τ}
    {T : Test W I J H} {i : V} {p : V → ℝ}
    {R : ℝ → Reference V D} {F : ℝ → (V → D → ℝ) → ℝ}

theorem logCost_nonneg (hH : 0 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hk : 0 ≤ k) :
    0 ≤ logCost H δ k := by
  have hl := Real.log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  unfold logCost
  positivity

theorem starLimit_nonneg (I : Type) [Fintype I] : 0 ≤ starLimit I := by
  unfold starLimit Axis.groupSize
  positivity

theorem Test.Identifies.time_cost (h : T.Identifies δ R F t p i) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    |deriv (fun s => W.M s * F s ((R s).mass t p)) 0| ≤ logCost H δ 0 * (W.M 0 * W.e) := by
  rw [h.plain_eq]
  exact (T.plain hd hd').trans_eq (by unfold logCost; ring)

theorem Test.Identifies.space_cost (h : T.Identifies δ R F t p i)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hk : 0 ≤ k) :
    k * |deriv (fun s => W.M s * (R s).A (F s) t p i) 0| ≤
      W.M 0 * (R 0).Q (F 0) t p i i / 2 + logCost H δ k * (W.M 0 * W.e) :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (h.absorb hd hd' hk)

end Entangled.Motion

namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (r : V) (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (F : Functional V m) {t : ℝ} (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))
    (v : Velocity t)

omit [Fintype V] in
theorem curve_data_zero :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h v
    D.data (t,p) = (W.M 0, W.w 0) := by
  simp only [data, coneData, coneCurve, weightAlong, zero_mul, add_zero, zero_smul,
    normal, endpoint]

omit [Fintype V] in
theorem curve_model_Q (i : V) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h v
    (D.model r β hα F).Q (t,p) i i =
      W.M 0 * (frozenReference n p hα W 0).Q (F (W.M 0,W.w 0)) t p i i := by
  intro W
  have h₀ : D.data (t,p) = (W.M 0, W.w 0) := D.curve_data_zero p ht h v
  simp only [Model.Q, model, h₀]
  rfl

end Entangled.ContinuousGrid.WindowData
