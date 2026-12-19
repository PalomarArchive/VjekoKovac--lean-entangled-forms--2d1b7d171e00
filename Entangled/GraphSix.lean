module

public import Entangled.GraphArmsCost
public import Entangled.GraphMajorant

/-!
# All six star costs in a fixed triangle

Changing the order of the three triangle vertices does not change
the dummy measures. Interchanging the two neighbours at a row keeps
the outside factors but assigns the two side matrices in reverse order.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Arms
open Finset Matrix Spectral Atom.Triangle MeasureTheory

variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype X] [DecidableEq X]
    (G : Graph V E) (μ σ : V → X → ℝ) (F : E → X × X → ℝ) (r s t v : V)

def six (M δ : ℝ) :=
  (cost G μ σ F s r t v δ + M * cost G μ σ F r s t v δ) +
  (cost G μ σ F t s r v δ + M * cost G μ σ F s t r v δ) +
  (cost G μ σ F r t s v δ + M * cost G μ σ F t r s v δ)

variable {G μ σ F r s t v}
    {B K : ℝ} {w : (V → X) → X → ℝ}
    (h : Control G μ σ F r s t B)
    (hw : Modes.Marginals (leftMass μ r s t v) (ρ μ r s t v) w K (cap V B))
    (hc : ∀ x y, |coeff G σ F r s t v x y| ≤ w x y)

theorem model_six (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (δ : ℝ) :
    (model h hw hc).stars δ = six G μ σ F r s t v (cap V B) δ := by
  simp only [Modes.TriangleData.stars, model, Modes.Star.cost, Atom.Triangle.star, six, cost,
    mat_transpose G μ F hrs.symm, mat_transpose G μ F hst, mat_transpose G μ F hrt,
    leftMass, ρ, or_comm, or_left_comm, leftPart, rightPart,
    incident, and_comm, and_left_comm, and_assoc]

theorem model_last (hrt : r ≠ t) (hst : s ≠ t) (δ : ℝ) :
    let d := model h hw hc
    d.sc.cost δ d.Zᵀ d.Jᵀ = cost G μ σ F t r s v δ := by
  simp only [model, Modes.Star.cost, Atom.Triangle.star, cost, mat_transpose G μ F hst,
    mat_transpose G μ F hrt, leftMass, ρ, or_comm, or_left_comm]

variable {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
    {A M : ℝ} {f₁ f₂ f₃ f₄ f₅ f₆ : Ω → ℝ}

theorem six_majorant (hM : 0 ≤ M)
    (h₁ : Majorant m f₁ A) (h₂ : Majorant m f₂ A)
    (h₃ : Majorant m f₃ A) (h₄ : Majorant m f₄ A)
    (h₅ : Majorant m f₅ A) (h₆ : Majorant m f₆ A) :
    Majorant m (fun u => (f₁ u + M * f₂ u) + (f₃ u + M * f₄ u) + (f₅ u + M * f₆ u))
      (3 * (1+M) * A) := by
  apply (((h₁.add (h₂.mul hM)).add (h₃.add (h₄.mul hM))).add (h₅.add (h₆.mul hM))).mono
  exact le_of_eq (by ring)

end Entangled.ContinuousGrid.Arms
