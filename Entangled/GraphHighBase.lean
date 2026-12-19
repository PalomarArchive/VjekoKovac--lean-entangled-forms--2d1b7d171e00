module

public import Entangled.GraphHighIdent
public import Entangled.GraphHighRows

/-!
# Measurable high-mode costs on the window

The first square uses every incident edge at r. For the third
square the outer weight is needed precisely when the distinguished
edge does not touch t. These expressions are measurable before
taking any spectral projection.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData

open Atom.Triangle MeasureTheory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {r s t : V} (he : touch G r D.e)
    (hs : ¬ touch G s D.e) (hrt : r ≠ t)

def highA (u : Parameter V) :=
  let d := (D.graph u).inside he s t
  let b := (D.graph u).incidence he hs hrt
  Modes.starA d.mass b.x d.F b.z

def highC (u : Parameter V) :=
  let d := (D.graph u).inside he s t
  let b := (D.graph u).incidence he hs hrt
  Modes.starC d.mass b.w (Function.uncurry d.W) d.J b.z

theorem highA_eq (hrs : r ≠ s) (hst : s ≠ t) :
    D.highA he hs hrt = D.outerRow r {r} false := by
  funext u
  exact ((D.graph u).high_first he hs hrs hrt hst).trans (D.high_outer r false u)

theorem highC_eq (hrs : r ≠ s) (hst : s ≠ t) :
    D.highC he hs hrt = D.outerRow t {t} (decide (¬ touch G t D.e)) := by
  funext u
  exact ((D.graph u).high_third he hs hrs hrt hst).trans
    (D.high_outer t (decide (¬ touch G t D.e)) u)

theorem highA_measurable (hrs : r ≠ s) (hst : s ≠ t) : Measurable (D.highA he hs hrt) := by
  rw [D.highA_eq he hs hrt hrs hst]
  exact D.outerRow_measurable _ _ _

theorem highC_measurable (hrs : r ≠ s) (hst : s ≠ t) : Measurable (D.highC he hs hrt) := by
  rw [D.highC_eq he hs hrt hrs hst]
  exact D.outerRow_measurable _ _ _

theorem highA_nonneg (hrs : r ≠ s) (hst : s ≠ t) (u : Parameter V) :
    0 ≤ D.highA he hs hrt u := by
  rw [D.highA_eq he hs hrt hrs hst]
  exact D.outerRow_nonneg _ _ _ _

theorem highC_nonneg (hrs : r ≠ s) (hst : s ≠ t) (u : Parameter V) :
    0 ≤ D.highC he hs hrt u := by
  rw [D.highC_eq he hs hrt hrs hst]
  exact D.outerRow_nonneg _ _ _ _

end Entangled.ContinuousGrid.WindowData
