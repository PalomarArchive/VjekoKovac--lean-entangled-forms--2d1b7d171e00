module

public import Entangled.MoveLogVariation

/-!
# Measurability of the logarithmic row test

The resolvent integral for the polarized Hessian is continuous in the
Gram entries and the two perturbations. Applying it with equal
perturbations avoids choosing measurable eigenvectors.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {δ : ℝ}

theorem continuous_rowHessian_entries (hd : 0 < δ) :
    Continuous (fun z : (I → J → ℝ) × (I → ℝ) =>
      rowHessian δ (Matrix.of z.1) (diagonal z.2)) := by
  let F (z : (I → J → ℝ) × (I → ℝ)) := (Matrix.of z.1)ᵀ
  let V (z : (I → J → ℝ) × (I → ℝ)) := F z * diagonal z.2 * Matrix.of z.1
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hG (i j : J) : ContinuousAt (fun y => (F y * (F y)ᵀ) i j) z := by
    simp only [F, Matrix.mul_apply, transpose_apply, Matrix.of_apply]
    fun_prop
  have hV (i j : J) : ContinuousAt (fun y => V y i j) z := by
    simp only [V, F, Matrix.mul_apply, transpose_apply, Matrix.of_apply]
    fun_prop
  simpa only [polarization_self hd, rowHessian, V, F] using
    polarization_continuousAt hd hG hV hV

theorem measurable_rowHessian_of_entries [MeasurableSpace X]
    (F : X → Matrix I J ℝ) (d : X → I → ℝ) (hd : 0 < δ)
    (hF : ∀ i j, Measurable (fun x => F x i j))
    (hm : ∀ i, Measurable (fun x => d x i)) :
    Measurable (fun x => rowHessian δ (F x) (diagonal (d x))) := by
  have hf : Measurable (fun x i j => F x i j) :=
    Measurable.of_eval fun i => Measurable.of_eval (hF i)
  have he : Measurable d := Measurable.of_eval hm
  have hmat (x : X) : Matrix.of (fun i j => F x i j) = F x := by
    ext i j
    rfl
  simpa only [Function.comp_def, hmat] using
    (continuous_rowHessian_entries (I := I) (J := J) hd).measurable.comp (hf.prodMk he)

end Entangled.Spectral
