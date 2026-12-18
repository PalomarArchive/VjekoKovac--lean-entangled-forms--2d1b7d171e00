module

public import Entangled.MovePath
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Differentiating the dual resolvent in §4.3

We differentiate on the distinguished column side of the matrix
identity from §4.2. The normalizer cancels from the quadratic form.
In coordinates at the base point, a is the inverse relative weight
of the row and b the relative weight of the distinguished column.
All bounds can therefore be obtained by pairing against the optimizer.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.MoveDual
open Matrix
open scoped Matrix.Norms.Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem entry {f : ℝ → Matrix I J ℝ} {D : Matrix I J ℝ} {x : ℝ}
    (h : HasDerivAt f D x) (i : I) (j : J) :
    HasDerivAt (fun t => f t i j) (D i j) x :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

theorem of_entry {f : ℝ → Matrix I J ℝ} {D : Matrix I J ℝ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (D i j) x) :
    HasDerivAt f D x := by
  let L : (I → J → ℝ) →L[ℝ] Matrix I J ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hh : HasDerivAt (fun t i j => f t i j) (fun i j => D i j) x :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  exact L.hasFDerivAt.comp_hasDerivAt x hh

theorem dot {f g : ℝ → Matrix I J ℝ} {A B : Matrix I J ℝ} {x : ℝ}
    (hf : HasDerivAt f A x) (hg : HasDerivAt g B x) :
    HasDerivAt (fun t => hsDot (f t) (g t)) (hsDot A (g x) + hsDot (f x) B) x := by
  simp only [hsDot_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (entry hf i j).mul (entry hg i j)

theorem product {f : ℝ → Matrix I J ℝ} {g : ℝ → Matrix J K ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {x : ℝ}
    (hf : HasDerivAt f A x) (hg : HasDerivAt g B x) :
    HasDerivAt (fun t => f t * g t) (A * g x + f x * B) x := by
  apply of_entry
  intro i k
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (entry hf i j).mul (entry hg j k)

theorem left {f : ℝ → Matrix J K ℝ} {D : Matrix J K ℝ} {x : ℝ}
    (A : Matrix I J ℝ) (hf : HasDerivAt f D x) :
    HasDerivAt (fun t => A * f t) (A * D) x := by
  simpa only [Matrix.zero_mul, zero_add] using product (hasDerivAt_const x A) hf

theorem right {f : ℝ → Matrix I J ℝ} {D : Matrix I J ℝ} {x : ℝ}
    (A : Matrix J K ℝ) (hf : HasDerivAt f D x) :
    HasDerivAt (fun t => f t * A) (D * A) x := by
  simpa only [Matrix.mul_zero, add_zero] using product hf (hasDerivAt_const x A)

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem diag {f : ℝ → I → ℝ} {d : I → ℝ} {x : ℝ}
    (hf : ∀ i, HasDerivAt (fun t => f t i) (d i) x) :
    HasDerivAt (fun t => diagonal (f t)) (diagonal d) x :=
  (diagonalLinearMap I ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr hf)

theorem inverse {f : ℝ → Matrix I I ℝ} {D : Matrix I I ℝ} {x : ℝ}
    (hf : HasDerivAt f D x) (hu : IsUnit (f x)) :
    HasDerivAt (fun t => (f t)⁻¹) (-((f x)⁻¹ * D * (f x)⁻¹)) x := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt x hf
  simp only [Function.comp_def, _root_.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, ← Matrix.nonsing_inv_eq_ringInverse,
    Matrix.coe_units_inv, IsUnit.unit_spec] at h
  exact h

end Entangled.Spectral.MoveDual
