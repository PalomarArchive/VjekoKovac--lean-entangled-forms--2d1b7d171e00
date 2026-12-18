module

public import Entangled.MoveTraceCone
public import Entangled.MoveStarError

/-!
# Trace-log weight estimates in the notation of the Gaussian chain rule

The mass-normalized matrix and its first variation agree locally with
the frozen-weight functional and its first Fréchet derivative. The
diagonal quantity to be absorbed is the same Q as in the heat identity.
-/

@[expose] public noncomputable section
namespace Entangled.Motion.Test
open ContinuousGrid Spectral Matrix Filter
open scoped Topology

variable {V D I J : Type} [Fintype V] [DecidableEq V] [Fintype D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ν : V → D → ℝ} {τ δ H : ℝ} {W : Weights V D ν τ} {r i : V}
    {t : ℝ} {p : V → ℝ} {R : ℝ → Reference V D}

/-- The two equalities near zero allow differentiation in the weights.
The identity at zero suffices for the diagonal term. -/
structure Identifies (T : Test W I J H) (δ : ℝ) (R : ℝ → Reference V D)
    (E : ℝ → (V → D → ℝ) → ℝ) (t : ℝ) (p : V → ℝ) (i : V) : Prop where
  plain : (fun s => E s ((R s).mass t p)) =ᶠ[𝓝 (0:ℝ)] fun s => potential δ (T.F.val s)
  first : (fun s => (R s).A (E s) t p i) =ᶠ[𝓝 (0:ℝ)] fun s => deriv (T.variation δ s) 0
  second : (R 0).Q (E 0) t p i i = T.Q δ

section
variable [DecidableEq D] {F : ℝ → (V → D → ℝ) → Matrix D I ℝ}
    {b : V → I → ℝ} (T : Test W D I H)

theorem identifies_column (hd : 0 < δ)
    (h : MovingTrace R t p r F T.F.val T.a.z b) (hi : i ≠ r) (hz : b i = T.b.z) :
    T.Identifies δ R (fun s X => potential δ (F s X)) t p i where
  plain := h.near.mono fun _ hs => congrArg (potential δ) hs.2
  first := by
    filter_upwards [h.A_Q_column hd i hi] with s hs
    exact hs.1.trans (by rw [hz]; exact (potential_measure_first hd _ _).deriv.symm)
  second := by
    refine (h.A_Q_column hd i hi).self_of_nhds.2.trans ?_
    rw [hz]
    exact (potential_measure_second hd _ _).deriv.symm

theorem identifies_row (hd : 0 < δ) (h : MovingTrace R t p r F T.F.val T.a.z b) :
    T.flip.Identifies δ R (fun s X => potential δ (F s X)) t p r where
  plain := h.near.mono fun _ hs =>
    (congrArg (potential δ) hs.2).trans (potential_transpose _ _).symm
  first := by
    filter_upwards [h.A_Q_row hd] with s hs
    exact hs.1.trans (potential_measure_first hd _ _).deriv.symm
  second := (h.A_Q_row hd).self_of_nhds.2.trans (potential_measure_second hd _ _).deriv.symm

end

namespace Identifies

variable {T : Test W I J H} {E : ℝ → (V → D → ℝ) → ℝ} (h : T.Identifies δ R E t p i)
include h

omit [Fintype V]
theorem differentiable (hd : 0 < δ) :
    DifferentiableAt ℝ (fun s => W.M s * E s ((R s).mass t p)) 0 ∧
    DifferentiableAt ℝ (fun s => W.M s * (R s).A (E s) t p i) 0 :=
  ⟨((EventuallyEq.rfl (f := W.M)).mul h.plain).differentiableAt_iff.mpr (T.differentiable hd).1,
   ((EventuallyEq.rfl (f := W.M)).mul h.first).differentiableAt_iff.mpr (T.differentiable hd).2⟩

theorem plain_eq :
    |deriv (fun s => W.M s * E s ((R s).mass t p)) 0| = T.plainError δ :=
  congrArg (fun x : ℝ => |x|) ((EventuallyEq.rfl (f := W.M)).mul h.plain).deriv_eq

theorem mixed_eq :
    |deriv (fun s => W.M s * (R s).A (E s) t p i) 0| = T.mixedError δ :=
  congrArg (fun x : ℝ => |x|) ((EventuallyEq.rfl (f := W.M)).mul h.first).deriv_eq

theorem mixed (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    |deriv (fun s => W.M s * (R s).A (E s) t p i) 0| ≤
      (H^2 + 4*H) * (3+2*H^2) * Real.log (2/δ) * W.M 0 * (H * W.e) +
      W.M 0 * Real.sqrt (12 * H ^ 2 * (3+2*H^2) *
        (Real.log (2/δ) * (H * W.e) * (R 0).Q (E 0) t p i i)) := by
  rw [h.mixed_eq, h.second]
  exact T.mixed hd hd'

theorem absorb (hd : 0 < δ) (hd' : δ ≤ 1/2) {k : ℝ} (hk : 0 ≤ k) :
    |deriv (fun s => W.M s * E s ((R s).mass t p)) 0| +
      k * |deriv (fun s => W.M s * (R s).A (E s) t p i) 0| ≤
        W.M 0 * (R 0).Q (E 0) t p i i / 2 + logCost H δ k * (W.M 0 * W.e) := by
  rw [h.plain_eq, h.mixed_eq, h.second]
  exact T.absorb hd hd' hk

end Identifies

end Entangled.Motion.Test
