module

public import Entangled.PlaneRegularModel
public import Entangled.PlaneMotion
public import Entangled.MoveScalarWindow

/-!
# Scalar motion and endpoints in the integrated heat estimate

The signed weight errors use the directional estimates of §4.3.
The boundary functional is exactly the projected scalar energy on
the given edge in either of its two orientations.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r i : V} (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (K : Fin (m+2) → Fin (m+2) → ℝ)

theorem scalar_motion (hj : Joined G r i) (hK : ∀ a b, |K a b| ≤ 1) (hβ : 0 ≤ β) :
    D.MotionBound r β hα (fun _ => Reference.scalar r i K)
      (4 * (4^8*2)^3) ((Reference.velocityCost L * (1+β)) * (12 * (4^8*2)^3)) := by
  constructor
  · intro t p ht h v W
    obtain ⟨d,hd,hb⟩ := (W.scalar_motion r i i K hK α
      (fun j => (hα j).1) (fun j => (hα j).2) ht).1
    rw [hd.deriv]
    exact hb.trans_eq (mul_assoc _ _ _)
  · intro t p ht h v j W
    obtain ⟨d,hd,hb⟩ := (W.scalar_motion r i j K hK α
      (fun k => (hα k).1) (fun k => (hα k).2) ht).2
    have hc := zero_le_one.trans (Reference.velocityCost_one L)
    have hq := (D.scalar_admissible β hα K hj).nonneg t p ht j
    rw [hd.deriv]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

def scalarKernel (f : E) (rev : Bool) (x y : Fin (m+2)) :=
  (shiftInput D.U f (if rev then (y,x) else (x,y))).re

omit [Fintype V] [DecidableEq V] in
theorem scalarKernel_bound (f : E) (rev : Bool) (x y : Fin (m+2)) :
    |D.scalarKernel f rev x y| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (shiftInput_bound D.unit _ _)

omit [Fintype V] [DecidableEq V] in
theorem scalarKernel_left (f : E) (rev : Bool) (y : Fin (m+2)) :
    D.scalarKernel f rev 0 y = 0 := by
  cases rev <;> cases y using Fin.cases <;> simp [scalarKernel, shiftInput, pad]

omit [Fintype V] [DecidableEq V] in
theorem scalarKernel_right (f : E) (rev : Bool) (x : Fin (m+2)) :
    D.scalarKernel f rev x 0 = 0 := by
  cases rev <;> cases x using Fin.cases <;> simp [scalarKernel, shiftInput, pad]

omit [Fintype V] [DecidableEq V] in
theorem scalar_joined (G : Graph V E) (f : E) (rev : Bool) :
    Joined G (if rev then G.right f else G.left f) (if rev then G.left f else G.right f) := by
  refine ⟨f, ?_⟩
  cases rev
  · rfl
  · exact Set.pair_comm _ _

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

omit [Fintype V] in
include hτ hm in
theorem scalar_endpoint_model (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (f : E) (rev : Bool) {t : ℝ} (ht : 0 < t) :
    let r := if rev then G.right f else G.left f
    let i := if rev then G.left f else G.right f
    let T := D.model r β hα (fun _ => Reference.scalar r i (D.scalarKernel f rev))
    T.Endpoint t (ENNReal.ofReal ((4:ℝ)^8) *
      (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  intro r i T u
  refine le_trans ?_ (D.scalar_endpoint S hτ hm hn hS hL f rev ht (t • u) α hα)
  refine lintegral_mono fun z => le_of_eq ?_
  let p := center L z + t • u
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  let H := fun x y => (shiftInput D.U f (x,y)).re
  change ENNReal.ofReal |W.mass * Reference.scalar r i (D.scalarKernel f rev)
    (((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p)| =
      ENNReal.ofReal (W.mass * W.scalarEdge α f rev H)
  have he : Reference.scalar r i (D.scalarKernel f rev) (W.massAt α) =
      W.scalarEdge α f rev H := by cases rev <;> rfl
  rw [D.data_mass hα ht p, he, abs_of_nonneg
    (mul_nonneg W.mass_pos.le (W.scalarEdge_nonneg hα ht _ _ _))]

end Entangled.ContinuousGrid.WindowData
