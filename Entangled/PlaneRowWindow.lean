module

public import Entangled.PlaneRowGain
public import Entangled.PlaneRowBound

/-!
# The switched heat estimates imply the row tests on a finite window

All integrals below use the original graph law. In particular neither
the time density nor the weight m is included twice. The signed
multiplier in the conclusion is the one in WindowData.graph.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Spectral MeasureTheory Matrix Set Real Column
open scoped ENNReal

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [Fintype J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β A B l δ : ℝ} {r : V}

/-- Diagonal heat variation with only the row variance changed. -/
def switchedQ (r : V) (E : Parameter V → (V → Fin (m+2) → ℝ) → ℝ)
    (u : Parameter V) : ℝ :=
  ((D.weights u).rowReference r).Q (E u) (positiveScale u.1) (center L u.2.2 + u.2.1) r r

/-- Single-block trace-log row test. -/
theorem star_row [DecidableEq I] (hn : 0 < n) (hr : r ∈ P) (hd : 0 < δ)
    (F : IncidentBlock G r I)
    (hq : Diagonal (D.law a b β) (D.switchedQ r
      (fun u X => potential δ (F.heatOp (D.weights u) D.K X))) A) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤ ENNReal.ofReal A :=
  hq.lintegral_mono (ae_of_all _ fun u =>
    F.unit_Q (D.weights u) D.K hn (positiveScale_pos u.1) hr hd)

/-- Two-block trace-log row test, with separate column indexing. -/
theorem join_row [DecidableEq I] [DecidableEq J] (hn : 0 < n) (hr : r ∈ P) (hd : 0 < δ)
    (F : IncidentBlock G r I) (C : IncidentBlock G r J)
    (hq : Diagonal (D.law a b β) (D.switchedQ r (fun u X =>
      potential δ ((F.heatOp (D.weights u) D.K X).fromCols (C.heatOp (D.weights u) D.K X)))) A) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal A :=
  hq.lintegral_mono (ae_of_all _ fun u =>
    F.join_unit_Q (D.weights u) C D.K hn (positiveScale_pos u.1) hr hd)

/-- The scalar square uses the original row and column masses. -/
theorem scalar_row_test {i : V} (hr : r ∈ P) (hi : r ≠ i)
    (F : Parameter V → Fin (m+2) → Fin (m+2) → ℝ)
    (hq : Diagonal (D.law a b β) (D.switchedQ r (fun u => Reference.scalar r i (F u))) A) :
    (∫⁻ u, ENNReal.ofReal (∑ y, (D.graph u).μ i y *
        (∑ x, (D.graph u).μ r x * (D.graph u).σ r x * F u x y)^2) ∂D.law a b β) ≤
      ENNReal.ofReal (A/4) := by
  let g := D.switchedQ r (fun u => Reference.scalar r i (F u))
  have hg : Diagonal (D.law a b β) (fun u => g u / 4) (A/4) := by
    refine ⟨hq.nonneg.mono fun _ hx => div_nonneg hx (by norm_num),
      hq.integrable.div_const _, ?_⟩
    rw [integral_div]
    exact div_le_div_of_nonneg_right hq.bound (by norm_num)
  apply hg.lintegral_mono (ae_of_all _ fun u => ?_)
  unfold g switchedQ
  rw [(D.weights u).scalar_unit_Q (positiveScale_pos u.1) hr hi (F u), mul_div_cancel_left₀ _
    (by norm_num : (4:ℝ) ≠ 0)]
  exact le_rfl

/-- Interpolation remainder coefficient, independent of the least area. -/
def exceptionalCoeff (G : Graph V E) := tailCoeff ((4^8)^2) ((4^8)^2) (starCoeff G)

variable (rev : Bool)

/-- Oriented row of the distinguished edge. -/
def pathRow : V := if rev then G.right D.e else G.left D.e

/-- The row square before changing variance, with the original unscaled S. -/
def exceptionalSquare [DecidableEq I] (F : IncidentBlock G (D.pathRow rev) I) (u : Parameter V) : ℝ :=
  let W := D.weights u
  energy ((W.pathOp rev W.μ)ᵀ * diagonal ((D.graph u).σ (D.pathRow rev)) * F.heatOp W D.K W.μ)

/-- The original row square is controlled at order H⁵. The hypotheses are
the heat estimates at the changed variance for every resolvent parameter
up to l, and for the single normalized edge at δ = (2K)⁻⁴. -/
theorem exceptional_row [DecidableEq I] (hn : 0 < n) (hr : D.pathRow rev ∈ P)
    (hh : 1 ≤ D.H) (hl : 0 < l) (hl' : l ≤ 1) (hlb : l * (4^8)^2 ≤ 1/4)
    (F : IncidentBlock G (D.pathRow rev) I) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hq : ∀ s, 0 < s → s ≤ l → Diagonal (D.law a b β) (D.switchedQ (D.pathRow rev)
      (fun u X => rarePotential s ((D.weights u).pathOp rev X) (F.heatOp (D.weights u) D.K X)))
        (A * D.H^3 * s⁻¹))
    (hg : Diagonal (D.law a b β) (D.switchedQ (D.pathRow rev) (fun u X =>
      potential D.tailDelta (D.K⁻¹ • (D.weights u).pathOp rev X))) (B * D.H^3)) :
    (∫⁻ u, ENNReal.ofReal (D.exceptionalSquare rev F u) ∂D.law a b β) ≤
      ENNReal.ofReal ((54 * cosh (√2)^2 * A / l + exceptionalCoeff G * B) * D.H^5) := by
  have hc : 0 ≤ exceptionalCoeff G := by
    have := starCoeff_pos G
    unfold exceptionalCoeff tailCoeff
    positivity
  refine D.integrated_recovery hh hl ha hb hc hq hg (ae_of_all _ fun u => ?_)
  exact cone_recover_rows G D.e D.U n (center L u.2.2 + u.2.1)
    (positiveScale_pos u.1) D.cutoff D.unit hn rev F hr D.K_ge_two le_rfl
    D.tailDelta_bounds.1 (D.tailDelta_bounds.2.trans (by norm_num)) hl hl' hlb

end Entangled.ContinuousGrid.WindowData
