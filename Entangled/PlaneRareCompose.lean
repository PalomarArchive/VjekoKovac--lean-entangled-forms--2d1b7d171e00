module

public import Entangled.PlaneRareJet
public import Entangled.PlaneScalePsi

/-!
# Retaining the distinguished pair in all derivatives

Scale out one common factor ρ from S and all its directional
derivatives before applying compactness. The energy has two such
factors. The bound also covers the empty ordinary product, when C
is a single column and by itself has no transverse decay.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter ContinuousGrid.Column
open scoped Matrix.Norms.Elementwise Topology

variable {X I J K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]

def Uniform (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (l B A : ℝ) : Prop :=
  ∀ (ρ : ℝ) (x : Matrix I J ℝ × Matrix I K ℝ), |ρ| ≤ B → ‖x‖ ≤ B →
    small l (ρ • x.1) → ContDiffAt ℝ 2 (Ψ l ρ) x ∧ |Ψ l ρ x| ≤ A ∧
      (∀ u, |fderiv ℝ (Ψ l ρ) x u| ≤ A * ‖u‖) ∧
      (∀ u v, |fderiv ℝ (fderiv ℝ (Ψ l ρ)) x u v| ≤ A * ‖u‖ * ‖v‖)

theorem compose {l B A ρ : ℝ} (ha : 0 ≤ A) (hρ : 0 < ρ) (hr : ρ ≤ B)
    (hu : Uniform I J K l B A)
    (S : X → Matrix I J ℝ) (C : X → Matrix I K ℝ) (x y z : X)
    (hs : small l (S x))
    (he : ContDiffAt ℝ 2 (fun v => rarePotential l (S v) (C v)) x)
    (hS : Jet (fun s u => S (x + s • y + u • z)) (B * ρ))
    (hC : Jet (fun s u => C (x + s • y + u • z)) B) :
    let E := fun v => rarePotential l (S v) (C v)
    |fderiv ℝ E x z| ≤ (A*B*B+A*B)*ρ^2 ∧
    |fderiv ℝ (fderiv ℝ E) x y z| ≤ (A*B*B+A*B)*ρ^2 := by
  let G := fun v => (ρ⁻¹ • S v, C v)
  let g := fun f : Matrix I J ℝ × Matrix I K ℝ => rarePotential l (ρ • f.1) f.2
  have heq : (fun v => rarePotential l (S v) (C v)) = (fun v => g (G v)) := by
    funext v
    exact congrArg (fun T => rarePotential l T (C v)) (smul_inv_smul₀ hρ.ne' (S v)).symm
  have hj : Jet (fun s u => G (x + s • y + u • z)) B := (hS.divide hρ).pair hC
  have hn : ‖G x‖ ≤ B := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := hj
    simpa only [zero_smul,add_zero] using h
  have hq : small l (ρ • (G x).1) := by
    change small l (ρ • ρ⁻¹ • S x)
    rwa [smul_inv_smul₀ hρ.ne']
  obtain ⟨hf,_,hd,hh⟩ := hu ρ (G x) ((abs_of_pos hρ).trans_le hr) hn hq
  rw [heq] at he ⊢
  exact Jet.compose_scaled (sq_nonneg ρ) ha (Ψ_scale_near _ _ hq) hf he hd hh hj

end Entangled.Spectral.PlaneRare
