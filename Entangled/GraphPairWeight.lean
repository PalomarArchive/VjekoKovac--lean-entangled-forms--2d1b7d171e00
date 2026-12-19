module

public import Entangled.PlaneStarSum
public import Entangled.PlaneRowExterior

/-!
# An original exterior edge joining two neighbours of the row

The neighbours are enumerated by the arms. Peel the left endpoint
into a single block and keep all other arms in the second block.
The two-block weighted Hilbert–Schmidt norm then expands to the
row square with the exterior edge as a weight.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Finset MeasureTheory Real Matrix

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- The factor left outside the normalization of a single arm. -/
theorem weighted_peel (μ d : X → ℝ) (ν : J → X → ℝ) (F : J → X → X → ℝ)
    (hm : ∀ x, 0 ≤ μ x) (hn : ∀ j y, 0 ≤ ν j y) (i : J) (j : {k // k ≠ i})
    (w : X → X → ℝ) :
    (∑ y : J → X, (∏ k, ν k (y k)) * (w (y i) (y j.val) *
      (∑ x, μ x * d x * ∏ k, F k x (y k))^2)) =
    pairEnergy (fun x y => w (x ()) (y j))
      ((massBlock μ (fun _ : Unit => ν i) (fun _ => F i))ᵀ * diagonal d *
        massBlock μ (fun k : {l // l ≠ i} => ν k.val) (fun k => F k.val)) := by
  let T := {k : J // k ≠ i}
  let Y := massBlock μ (fun k : T => ν k.val) (fun k => F k.val)
  let A := massBlock μ (fun _ : Unit => ν i) (fun _ => F i)
  have he (z : Unit → X) (y : T → X) :
      (Aᵀ * diagonal d * Y) z y = (√(ν i (z ())) * ∏ k : T, √(ν k.val (y k))) *
      ∑ x, μ x * d x * F i x (z ()) * ∏ k : T, F k.val x (y k) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply]
    simp only [A, Y, massBlock, Matrix.of_apply, Fintype.prod_unique]
    linear_combination
      F i x (z ()) * √(ν i (z ())) * d x * (∏ k : T, F k.val x (y k)) *
        (∏ k : T, √(ν k.val (y k))) * sq_sqrt (hm x)
  rw [pairEnergy, ← Fintype.sum_prod_type']
  let e : (J → X) ≃ ((Unit → X) × (T → X)) :=
    (Equiv.funSplitAt i X).trans
      (Equiv.prodCongr (Equiv.funUnique Unit X).symm (Equiv.refl _))
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change _ = w (y i) (y j.val) * (Aᵀ * diagonal d * Y) (fun _ => y i) (fun k => y k.val) ^ 2
  rw [he, mul_pow, mul_pow, sq_sqrt (hn i _), ← prod_pow]
  simp only [sq_sqrt (hn _ _)]
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => ν k (y k)) i]
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => F k _ (y k)) i]
  simp only [← mul_assoc]
  ring

namespace WindowData
variable {V E I : Type} [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {r : V} [Fintype I] [DecidableEq I] (A : IncidentBlock G r I)

def squareAt (u : Parameter V) (y : I → Fin (m+2)) :=
  (∑ x, (D.graph u).μ r x * (D.graph u).σ r x * ∏ j, D.arm A u j x (y j))^2

omit [DecidableEq I] in
theorem squareAt_nonneg (u : Parameter V) (y : I → Fin (m+2)) :
    0 ≤ D.squareAt A u y := sq_nonneg _

theorem weighted_starSquare (i : I) (j : {k // k ≠ i}) (ho : ∀ k, A.edge k ≠ D.e)
    (u : Parameter V) :
    (∑ y : I → Fin (m+2), (∏ k, (D.graph u).μ (A.other k) (y k)) *
      (|(D.graph u).F D.e (y i, y j.val)| * D.squareAt A u y)) =
    D.exteriorSquare (A.single i) (A.rest i) () j u := by
  have he : D.arm A u = A.kernel (D.weights u) D.K :=
    funext fun k => D.arm_bounded A u k (ho k)
  simp only [squareAt, he, exteriorSquare, D.op_single A i u, D.op_rest A i u]
  exact weighted_peel ((D.graph u).μ r) ((D.graph u).σ r)
    (fun k => (D.graph u).μ (A.other k)) (A.kernel (D.weights u) D.K)
    ((D.graph u).nonneg r) (fun k => (D.graph u).nonneg (A.other k)) i j
    (fun x y => |(D.graph u).F D.e (x,y)|)

end WindowData
end Entangled.ContinuousGrid
