module

public import Entangled.MoveStar
public import Entangled.MovePathAxes
public import Entangled.MoveEdgeCurve

/-!
# The trace-log matrices on the Gaussian grid

The column carrying the distinguished edge and the column in whose
measure we vary can be different. The former is determined by the
graph. The latter is selected by q, with none meaning zero insertion.
A shared row uses the same axis for all adjacent blocks.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Set ContinuousGrid Spectral Finset

variable {V D I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {B C T e H H' : ℝ} {a : Axis I B e} {b : Axis J C e} {c : Axis K T e}

/-- Numerical hypotheses of the mixed trace-log estimate. -/
structure Within (a : Axis I B e) (b : Axis J C e) (H : ℝ) : Prop where
  one : 1 ≤ H
  left : B ≤ H
  right : C ≤ H
  velocity : ∀ x y, a.u x + b.u y ≤ H

theorem Within.flip (h : Within a b H) : Within b a H :=
  ⟨h.one, h.right, h.left, fun x y => (add_comm _ _).trans_le (h.velocity y x)⟩

theorem Within.join (f : Within a b H) (g : Within a c H') :
    Within a (b.join c) (H + H') :=
  have h := le_add_of_nonneg_right (zero_le_one.trans g.one) (a := H)
  have h' := le_add_of_nonneg_left (zero_le_one.trans f.one) (a := H')
  ⟨f.one.trans h, f.left.trans h, add_le_add f.right g.right, by
    rintro x (y|z)
    · exact (f.velocity x y).trans h
    · exact (g.velocity x z).trans h'⟩

/-- One bound for the mass, moment and speed terms. -/
def starLimit (I : Type) [Fintype I] : ℝ :=
  1 + 2 * 4^8 + Axis.groupSize I (2 * 4^8) + (8 + Fintype.card I * 8)

variable {m : ℕ} {t τ : ℝ} (n : ℕ) {α : V → ℝ} (p : V → ℝ) (ht : 0 < t)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (r : V) [DecidableEq I] (v : I → V)
    (q mark : Option I) (F : I → Fin (m+2) → Fin (m+2) → ℝ)
    (hf : ∀ j x y, |F j x y| ≤ 1)
    (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) τ)

def gridStar :
    Block (W.axis (gridSlice n m α p hα ht r true)) (pathAux n m p ht hα v q W) := by
  let A := W.star (gridSlice n m α p hα ht r true) (i := v)
    (fun j => gridSlice n m α p hα ht (v j) (decide (q = some j))) mark F hf
  unfold pathAux
  split
  · exact A.off W
  · exact A

theorem gridStar_val (s : ℝ) (hm : 0 < W.M s) (hw : ∀ k x, 0 < W.w s k x) :
    (gridStar n p ht hα r v q mark F hf W).val s =
      massBlock (fun x => varianceMass n m α t p r x * W.γ s r x)
        (fun j y => varianceMass n m α t p (v j) y * W.γ s (v j) y)
        (W.starKernel (r := r) (i := v) mark F s) := by
  have H := W.star_eq (gridSlice n m α p hα ht r true) (i := v)
    (fun j => gridSlice n m α p hα ht (v j) (decide (q = some j))) mark F hf s hm hw
  cases q <;> exact H

theorem gridStar_within (hv : ∀ k x, W.speed k x ≤ 8) :
    Within (W.axis (gridSlice n m α p hα ht r true))
      (pathAux n m p ht hα v q W) (starLimit I) := by
  have hg : 0 ≤ Axis.groupSize I (2 * 4^8) := by unfold Axis.groupSize; positivity
  have hn : (0:ℝ) ≤ Fintype.card I := by positivity
  refine ⟨by unfold starLimit; linarith, by unfold starLimit; linarith,
    by unfold starLimit; linarith, fun x y => ?_⟩
  have H := W.columns_speed (i := v)
    (fun j => gridSlice n m α p hα ht (v j) (decide (q = some j))) (by positivity) hv y
  have he : (pathAux n m p ht hα v q W).u y ≤ Fintype.card I * (8:ℝ) := by
    unfold pathAux
    split <;> exact H
  exact (add_le_add (hv r x) he).trans (le_add_of_nonneg_left (by positivity))

end Entangled.Motion

namespace Entangled.ContinuousGrid.IncidentBlock
open Set Motion Spectral

variable {V E I : Type} [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq V]
    {G : Graph V E} {r : V} {m : ℕ} {t τ : ℝ} {α : V → ℝ}
    (A : IncidentBlock G r I) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (n : ℕ) (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t) (q : Option I)

def moving :=
  gridStar n p ht hα r A.other q (A.mark e) (A.raw U) (A.raw_bound hU)
    (coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d)

theorem moving_zero :
    (A.moving e U n p ht hτ hU hα h d q).val 0 =
      A.op (coneWeights G e U n p ht hτ hU) α (4/τ^2) := by
  let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
  rw [moving, gridStar_val _ _ _ _ _ _ _ _ _ _ _ _ X.pos X.wpos, op]
  congr 1
  · exact funext (coneCurve_massAt G e U n p ht hτ hU h d α r)
  · exact funext fun j => funext (coneCurve_massAt G e U n p ht hτ hU h d α (A.other j))
  · exact funext fun j => funext fun x => funext fun y =>
      (A.kernel_coneCurve e U n p ht hτ hU h d j x y).symm

theorem moving_within :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    Within (X.axis (gridSlice n m α p hα ht r true))
      (pathAux n m p ht hα A.other q X) (starLimit I) :=
  gridStar_within n p ht hα r A.other q _
    (cone_speed n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d)

end Entangled.ContinuousGrid.IncidentBlock
