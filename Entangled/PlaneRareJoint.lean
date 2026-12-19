module

public import Entangled.MoveTraceStar
public import Entangled.AtomWeights

/-!
# Two simultaneous column variations

The mixed Hessian differentiates two distinct column measures. The
direction of one coordinate does not depend on the other. The exact
factorization below also covers vertices absent from a block.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Spectral Matrix Finset

variable {V D I J : Type} [DecidableEq V] [Fintype I] [Fintype J] [DecidableEq J]
    (R : Reference V D) {t : ℝ} {p : V → ℝ} {r : V}

/-- Joint, in the order j then i, with both column directions fixed
at the original point. -/
def Joint (t : ℝ) (p : V → ℝ) (r : V) (C : (V → D → ℝ) → Matrix D J ℝ)
    (w : V → J → ℝ) : Prop :=
  ∀ i j, i ≠ r → j ≠ r → i ≠ j → ∀ s u : ℝ,
    C (R.mass t p + s • (t • R.first t p j) + u • (t • R.first t p i)) =
      weightedColumns (weightedColumns (C (R.mass t p)) (s • w j)) (u • w i)

theorem sqrt_mass_plane (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x)
    (i j : V) (hne : i ≠ j) (s u : ℝ) (k : V) (x : D) :
    Real.sqrt ((R.mass t p + s • (t • R.first t p j) + u • (t • R.first t p i)) k x) =
      Real.sqrt ((R.mass t p + s • (t • R.first t p j)) k x) *
        Real.sqrt (1 + u * (if k = i then R.Z t p k x else 0)) := by
  by_cases hk : k = i
  · subst k
    have hh : (R.mass t p + s • (t • R.first t p j)) i x = R.mass t p i x := by
      rw [R.mass_line ht, ite_eq_right hne, mul_zero, add_zero, mul_one]
    rw [Pi.add_apply, Pi.add_apply, hh]
    change Real.sqrt ((R.mass t p + u • (t • R.first t p i)) i x) = _
    rw [R.mass_line ht, Real.sqrt_mul (hm i x).le]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, first, ite_eq_right hk, mul_zero,
    add_zero, Real.sqrt_one, mul_one]

theorem joint_block [Fintype D] [DecidableEq D] (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x)
    {v : I → V} (hv : Function.Injective v)
    (F : I → D → D → ℝ) [DecidableEq I] :
    R.Joint t p r (fun X => massBlock (X r) (fun k => X (v k)) F)
      (R.columnZ t p v) := by
  intro i j hi hj hne s u
  ext x y
  rw [weightedColumns, weightedColumns, mul_diagonal, mul_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, massBlock, Matrix.of_apply,
    R.sqrt_mass_plane ht hm i j hne, R.mass_line ht, ite_eq_right (Ne.symm hi),
    ite_eq_right (Ne.symm hj), mul_zero, add_zero, Real.sqrt_one, mul_one,
    Real.sqrt_mul (hm _ _).le, prod_mul_distrib, R.columnZ_sqrt hv, mul_assoc]

theorem joint_edge [Fintype D] [DecidableEq D] (ht : 0 < t)
    (hm : ∀ i x, 0 < R.mass t p i x) {k : V} (F : D → D → ℝ) :
    R.Joint t p r (fun X => Atom.matrixOf (X r) (X k) F)
      (fun i y => if k = i then R.Z t p k y else 0) := by
  intro i j hi hj hne s u
  ext x y
  rw [weightedColumns, weightedColumns, mul_diagonal, mul_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, Atom.matrixOf, Matrix.of_apply,
    R.sqrt_mass_plane ht hm i j hne, R.mass_line ht, ite_eq_right (Ne.symm hi),
    ite_eq_right (Ne.symm hj), mul_zero, add_zero, Real.sqrt_one, mul_one,
    Real.sqrt_mul (hm _ _).le, mul_assoc]

end Entangled.ContinuousGrid.Reference
