module

public import Entangled.PlaneRowLaw
public import Entangled.PlaneModel

/-!
# Returning a scaled heat budget to the original graph law

The factor M in Model.Q and the time and Gaussian densities in
Model.weightedQ are now part of the measure. The remaining matrix is
the actual second derivative at fixed weights.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Finset Transport Column

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β A : ℝ} (r : V) {α : V → ℝ}
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (F : Functional V m)

def originalQ (β : ℝ) (u : Parameter V) : V → V → ℝ :=
  let T := D.model r β hα F
  let s := (positiveScale u.1, center L u.2.2 + u.2.1)
  (T.R s).Q (T.E s) s.1 s.2

theorem weightedQ_eq (β : ℝ) (x : ScaledPoint V) (hx : 0 < x.1) (i j : V) :
    (D.model r β hα F).weightedQ x i j =
      (D.weights (toParameter x)).mass * D.originalQ r hα F β (toParameter x) i j *
        shiftDensity β x.2.2 / x.1 := by
  have he : positiveScale x.1 = x.1 := ite_eq_left hx
  have hm : (D.weights (toParameter x)).mass = (D.data (point L x.1 x.2)).1 := by
    change normal n D.τ _ (positiveScale x.1) _ _ = _
    rw [he]
    rfl
  rw [hm]
  simp only [originalQ, toParameter, he]
  rfl

theorem weighted_heat_eq (β : ℝ) (x : ScaledPoint V) (hx : 0 < x.1) :
    let T := D.model r β hα F
    Column.heat r T.vel (T.weightedQ x) =
      (D.weights (toParameter x)).mass *
        Column.heat r T.vel (D.originalQ r hα F β (toParameter x)) *
        shiftDensity β x.2.2 / x.1 := by
  intro T
  simp only [T, Column.heat, D.weightedQ_eq r hα F β x hx, mul_add, add_mul, add_div,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Transport the signed heat inequality, including integrability. -/
theorem budget_law (ha : 0 < a) (hβ : 0 < β)
    (h : let T := D.model r β hα F
         Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ A) :
    Budget (D.law a b β) r (fun _ => (D.model r β hα F).vel) (D.originalQ r hα F β) A := by
  let T := D.model r β hα F
  have hh := scaled_transfer ha hβ D.mass_measurable (fun u => (D.weights u).mass_pos.le)
    (fun u => Column.heat r T.vel (D.originalQ r hα F β u))
    (fun x => Column.heat r T.vel (T.weightedQ x)) (D.weighted_heat_eq r hα F β) h.integrable
  exact ⟨hh.1, hh.2.trans_le h.bound⟩

/-- Transport any one of the nonnegative diagonal estimates separately. -/
theorem diagonal_law (ha : 0 < a) (hβ : 0 < β) (i : V)
    (h : Diagonal (scaledBase V a b) (fun x => (D.model r β hα F).weightedQ x i i) A) :
    Diagonal (D.law a b β) (fun u => D.originalQ r hα F β u i i) A :=
  scaled_transfer_diagonal ha hβ D.mass_measurable (fun u => (D.weights u).mass_pos)
    _ _ (fun x hx => D.weightedQ_eq r hα F β x hx i i) h

end Entangled.ContinuousGrid.WindowData
