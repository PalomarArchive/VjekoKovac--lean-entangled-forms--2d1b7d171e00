module

public import Entangled.MoveLogSize
public import Entangled.LargeComplement

/-!
# Discarding unused variables in an attached matrix

The column indexed by the triangle endpoint and the outside variables
is compared with the column indexed only by incident edges. The
quadratic form of the row Gram matrix costs the total mass of the
discarded coordinates. These estimates also allow zero atoms.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Finset Matrix Real

variable {I D Ω : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype Ω]

/-- Passing from full columns to active columns in the row Gram inequality. -/
theorem gram_attach (μ η : D → ℝ) (ν : I → D → ℝ) (K : D → D → ℝ)
    (F : I → D → D → ℝ) (hm : ∀ i y, 0 ≤ ν i y)
    (m : Ω → ℝ) (hn : ∀ h, 0 ≤ m h) (p : Ω → I → D) (M : ℝ)
    (hp : ∀ f : (I → D) → ℝ, (∀ y, 0 ≤ f y) →
      (∑ h, m h * f (p h)) ≤ M * ∑ y, (∏ i, ν i (y i)) * f y) :
    gramOrder M (Modes.attach (fun h x => Real.sqrt (m h) * ∏ i, F i x (p h i))
      (Atom.matrixOf μ η K))
      (massBlock μ (fun o : Option I => o.elim η ν) (fun o => o.elim K F)) := by
  intro z
  let A := Modes.attach (fun h x => Real.sqrt (m h) * ∏ i, F i x (p h i)) (Atom.matrixOf μ η K)
  let B := massBlock μ (fun o : Option I => o.elim η ν) (fun o => o.elim K F)
  let g (y : I → D) (b : D) := ∑ x, z x * ((∏ i, F i x (y i)) * Atom.matrixOf μ η K x b)
  have he (h : Ω) (b : D) : (z ᵥ* A) (h,b) = √(m h) * g (p h) b := by
    simp only [A, Modes.attach, vecMul, dotProduct, Modes.blocks_apply, Matrix.of_apply,
      g, Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have he' (y : Option I → D) : (z ᵥ* B) y =
      (∏ i, √(ν i (y (some i)))) * g (fun i => y (some i)) (y none) := by
    simp only [B, vecMul, dotProduct, g, Finset.mul_sum, massBlock, Matrix.of_apply,
      Atom.matrixOf, Fintype.prod_option, Option.elim_none, Option.elim_some]
    exact sum_congr rfl fun x _ => by ring
  let f (y : I → D) := ∑ b, g y b ^ 2
  have ha : (∑ j, (z ᵥ* A) j ^ 2) = ∑ h, m h * f (p h) := by
    simp only [Fintype.sum_prod_type, he, mul_pow, sq_sqrt (hn _), f, Finset.mul_sum]
  have hb : (∑ j, (z ᵥ* B) j ^ 2) = ∑ y : I → D, (∏ i, ν i (y i)) * f y := by
    let e : (Option I → D) ≃ ((I → D) × D) :=
      (Equiv.piOptionEquivProd (β := fun _ : Option I => D)).trans (Equiv.prodComm _ _)
    simp only [f, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun y => ?_
    rw [he', mul_pow, ← prod_pow]
    simp only [sq_sqrt (hm _ _)]
    rfl
  change (∑ j, (z ᵥ* A) j ^ 2) ≤ M * ∑ j, (z ᵥ* B) j ^ 2
  rw [ha,hb]
  exact hp f (fun y => sum_nonneg fun b _ => sq_nonneg _)

end Entangled.Spectral
