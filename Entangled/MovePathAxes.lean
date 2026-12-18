module

public import Entangled.MovePathCurve
public import Entangled.MoveSlice

/-!
# Measure directions on the distinguished star

Each endpoint has its own switch. For the other arms of the star,
select a single column for insertion, or none. In the empty product
the column label has only one possible value and its direction is zero.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Finset

variable {V J : Type} {t τ : ℝ} (n m : ℕ) {α : V → ℝ} (p : V → ℝ)
    (ht : 0 < t) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

def pathSlice (i : V) (active : Bool) :
    Slice (fun l => enlargedMass n m t (p l)) i (4^8) :=
  { gridSlice n m α p hα ht i true with
    z := if active then fun x => cellDirection (cellMeasure n m x) (α i) t (p i)
         else fun _ => 0
    moment := by
      cases active
      · intro x
        simp only [Bool.false_eq_true, ite_false, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact mul_nonneg (by positivity) (enlargedMass_nonneg n m ht _ _)
      · exact (gridSlice n m α p hα ht i true).moment }

theorem pathSlice_allowed (i : V) (active : Bool) :
    AllowedInsertion n m α t p i (pathSlice n m p ht hα i active).z := by
  cases active
  · exact insertion_zero n m ht p i
  · exact insertion_direction n m hα ht p i

variable [Fintype J] [DecidableEq J] (v : J → V) (q : Option J)
    (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) τ)

def pathAux : Axis (J → Fin (m+2)) (Axis.groupSize J (2 * 4^8)) W.e :=
  let X := Axis.pack (fun j => W.axis (gridSlice n m α p hα ht (v j) (decide (q = some j))))
    (by positivity) W.e_nonneg
  if q = none then X.off else X

theorem pathAux_r (y : J → Fin (m+2)) :
    (pathAux n m p ht hα v q W).r y =
      ∏ j, W.radius (gridSlice n m α p hα ht (v j) (decide (q = some j))) (y j) := by
  unfold pathAux
  split <;> rfl

theorem pathAux_none : (pathAux n m p ht hα v none W).z = fun _ => 0 := by
  simp only [pathAux, ite_true]
  rfl

theorem pathAux_some (j : J) (y : J → Fin (m+2)) :
    (pathAux n m p ht hα v (some j) W).z y =
      cellDirection (cellMeasure n m (y j)) (α (v j)) t (p (v j)) := by
  simp only [pathAux, reduceCtorEq, ite_false, Axis.pack, Weights.axis, gridSlice,
    Option.some.injEq, decide_eq_true_eq, Fintype.prod_ite_eq]

end Entangled.ContinuousGrid
