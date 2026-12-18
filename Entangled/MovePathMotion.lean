module

public import Entangled.MovePathAxes
public import Entangled.MovePathWindow
public import Entangled.MoveResolvent

/-!
# Resolvent motion on the cone weights of §6.1

The two bounds in §4.3 hold at each regular base point in any scaled
direction. In the mixed bound one may insert at either endpoint, or in
one of the ordinary columns. The cost uses the enlarged measures and is
independent of the lower cutoff and of the number of grid cells.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Spectral Matrix Finset

variable {V E J : Type} [Fintype E] [DecidableEq V] [Fintype J] [DecidableEq J]
    {m : ℕ} {t τ l : ℝ} {α : V → ℝ}
    (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ)
    (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t)

theorem coneCurve_aux (v : J → V) (q : Option J) (y : J → Fin (m+2)) :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    let W := coneWeights G e U n p ht hτ hU
    (pathAux n m p ht hα v q X).r y = ∏ j, Real.sqrt (W.massAt α (v j) (y j)) := by
  intro X W
  rw [pathAux_r]
  exact prod_congr rfl fun j _ => congrFun (coneCurve_radius G e U n p ht hτ hU h d
    α (v j) (gridSlice n m α p hα ht (v j) (decide (q = some j))) rfl) _

/-- This constant depends only on λ and the number of ordinary columns. -/
def pathCost (J : Type) [Fintype J] (l : ℝ) :=
  MoveDual.cost l (16 * (4^8)^2) (2 * 4^8) (2 * 4^8) (Axis.groupSize J (2 * 4^8))

theorem cone_resolvent_motion (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (rev za zb : Bool) (v : J → V) (q : Option J)
    (F : J → Fin (m+2) → Fin (m+2) → ℝ) (hF : ∀ j x y, |F j x y| ≤ 1) :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    let W := coneWeights G e U n p ht hτ hU
    let i := if rev then G.right e else G.left e
    let j := if rev then G.left e else G.right e
    let S := if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α
    let C := massBlock (W.massAt α i) (fun k => W.massAt α (v k)) F
    let a := pathSlice n m p ht hα i (if rev then zb else za)
    let b := pathSlice n m p ht hα j (if rev then za else zb)
    let c := pathAux n m p ht hα v q X
    let R := X.movingRare i j l S C a.z b.z c.z
    small l S ∧ small l Sᵀ ∧
    DifferentiableAt ℝ (fun s => R s 0) 0 ∧
    DifferentiableAt ℝ (fun s => deriv (R s) 0) 0 ∧
    |deriv (fun s => R s 0) 0| ≤ X.M 0 * (pathCost J l * X.e) ∧
    |deriv (fun s => deriv (R s) 0) 0| ≤ X.M 0 * (6 * pathCost J l * X.e) := by
  intro X W i j S C a b c R
  have ha := pathSlice_allowed n m p ht hα (G.left e) za
  have hb := pathSlice_allowed n m p ht hα (G.right e) zb
  obtain ⟨hlS,hlT,hpath⟩ := cone_path_move (K := J → Fin (m+2)) G e U n p ht hτ hU hα hn hl hlb ha hb
  have hC (r : V) (x : Fin (m+2)) (y : J → Fin (m+2)) :
      |massBlock (W.massAt α r) (fun k => W.massAt α (v k)) F x y| ≤
        Real.sqrt (W.massAt α r x) * c.r y := by
    rw [show c.r y = _ from coneCurve_aux G e U n p ht hτ hU hα h d v q y]
    exact massBlock_path_entry _ _ hF x y
  have hh : small l S ∧ small l Sᵀ ∧
      MovePath l S C a.z b.z (X.radius a) (X.radius b) c.r (16 * (4^8)^2) := by
    rw [show X.radius a = _ from coneCurve_radius G e U n p ht hτ hU h d α i a rfl,
      show X.radius b = _ from coneCurve_radius G e U n p ht hτ hU h d α j b rfl]
    cases rev
    · exact ⟨hlS, hlT, (hpath c.r c.hr).1 _ (hC (G.left e))⟩
    · exact ⟨hlT, by simpa only [S, ite_true, Matrix.transpose_transpose] using hlS,
        (hpath c.r c.hr).2 _ (hC (G.right e))⟩
  obtain ⟨hs,hts,hp⟩ := hh
  exact ⟨hs, hts, (X.movingRare_deriv i j l S C hs hts a.z b.z c.z).differentiableAt,
    (X.movingRare_mixed_deriv i j l S C hs hts a.z b.z c.z).differentiableAt,
    X.movingRare_bound a b c (by positivity) hl.le hs hts hp,
    X.movingRare_mixed_bound a b c (by positivity) hl.le hs hts hp⟩

end Entangled.ContinuousGrid
