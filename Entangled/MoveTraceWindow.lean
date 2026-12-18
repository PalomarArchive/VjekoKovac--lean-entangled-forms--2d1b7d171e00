module

public import Entangled.MoveTraceMotion
public import Entangled.MoveStarWindow

/-!
# Identification of the tests in the integrated trace-log estimate

For both matrix shapes and both orientations, the derivatives used
in the fixed-scale estimates are the Gaussian A and Q variations
of the product functional with the weights held fixed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Spectral Matrix

variable {V E I J : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {α : V → ℝ} {r : V} {δ t : ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (A : IncidentBlock G r I) (B : IncidentBlock G r J)
    (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))
    (d : Velocity t)

def frozenStar (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) D.τ) :=
  frozenBlock n p W r A.other (A.mark D.e) (A.raw D.U)

theorem starFamily_column (hn : 0 < n) (hd : 0 < δ) (i : V) (hi : i ≠ r) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h d
    (D.starFamily hα A (traceIndex A.other i) t p ht h d).Identifies δ
      (frozenReference n p hα W) (fun s X => potential δ (D.frozenStar A p W s X)) t p i := by
  intro W
  exact Test.identifies_column _ hd
    (A.moving_trace D.e D.U n p ht D.cutoff D.unit hα h d (traceIndex A.other i) hn) hi rfl

theorem starFamily_row (hn : 0 < n) (hd : 0 < δ) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h d
    (D.rowFamily (D.starFamily hα A none) t p ht h d).Identifies δ
      (frozenReference n p hα W) (fun s X => potential δ (D.frozenStar A p W s X)) t p r := by
  intro W
  exact Test.identifies_row (D.starFamily hα A none t p ht h d) hd
    (A.moving_trace D.e D.U n p ht D.cutoff D.unit hα h d none hn)

theorem joinFamily_column (hn : 0 < n) (hd : 0 < δ) (i : V) (hi : i ≠ r) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h d
    (D.joinFamily hα A B (traceIndex A.other i) (traceIndex B.other i) t p ht h d).Identifies δ
      (frozenReference n p hα W) (fun s X =>
        potential δ ((D.frozenStar A p W s X).fromCols (D.frozenStar B p W s X))) t p i := by
  intro W
  exact Test.identifies_column _ hd
    ((A.moving_trace D.e D.U n p ht D.cutoff D.unit hα h d (traceIndex A.other i) hn).join
      (B.moving_trace D.e D.U n p ht D.cutoff D.unit hα h d (traceIndex B.other i) hn)) hi rfl

theorem joinFamily_row (hn : 0 < n) (hd : 0 < δ) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h d
    (D.rowFamily (D.joinFamily hα A B none none) t p ht h d).Identifies δ
      (frozenReference n p hα W) (fun s X =>
        potential δ ((D.frozenStar A p W s X).fromCols (D.frozenStar B p W s X))) t p r := by
  intro W
  exact Test.identifies_row (D.joinFamily hα A B none none t p ht h d) hd
    ((A.moving_trace D.e D.U n p ht D.cutoff D.unit hα h d none hn).join
      (B.moving_trace D.e D.U n p ht D.cutoff D.unit hα h d none hn))

end Entangled.ContinuousGrid.WindowData
