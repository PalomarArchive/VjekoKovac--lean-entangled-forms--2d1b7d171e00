module

public import Entangled.PlaneRareCalc

/-!
# Scaling the distinguished factor of the resolvent

Write S = ρT. The factor ρ² can be extracted from the potential by
changing the resolvent parameter from λ to λρ². The same identity holds
on a neighbourhood of the matrix pair. No positivity or spectral gap
between individual eigenvalues is needed for this identity.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter
open scoped Topology

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    {l ρ : ℝ}

def Ψ (l ρ : ℝ) (x : Matrix I J ℝ × Matrix I K ℝ) :=
  rarePotential (l * ρ^2) x.1 x.2

omit [Fintype I] [Fintype K] in
theorem scaled_gram (l ρ : ℝ) (T : Matrix I J ℝ) :
    1 - l • ((ρ • T) * (ρ • T)ᵀ) = 1 - (l * ρ^2) • (T * Tᵀ) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul ρ ρ, ← sq, smul_smul]

theorem Ψ_scale (T : Matrix I J ℝ) (C : Matrix I K ℝ)
    (h : IsUnit (1 - l • ((ρ • T) * (ρ • T)ᵀ))) :
    rarePotential l (ρ • T) C = ρ^2 * Ψ l ρ (T,C) := by
  have hh := h
  rw [scaled_gram] at hh
  unfold Ψ rarePotential
  dsimp only
  rw [← P_gram h, ← P_gram hh, P, P, R, R, scaled_gram, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul ρ ρ, ← sq, Matrix.smul_mul, hsDot_smul']

section Operator
open scoped Matrix.Norms.Operator

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}

theorem Ψ_smooth {a : X → ℝ} {S : X → Matrix I J ℝ} {C : X → Matrix I K ℝ}
    (ha : ContDiffAt ℝ 2 a z)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => S y i j) z)
    (hc : ∀ i k, ContDiffAt ℝ 2 (fun y => C y i k) z)
    (hu : IsUnit (1 - (l * (a z)^2) • (S z * (S z)ᵀ))) :
    ContDiffAt ℝ 2 (fun y => Ψ l (a y) (S y,C y)) z := by
  have hA : ContDiffAt ℝ 2 (fun y => 1 - (l * (a y)^2) • (S y * (S y)ᵀ)) z :=
    contDiffAt_const.sub ((contDiffAt_const.mul (ha.pow 2)).fun_smul (gram_smooth hs))
  have hR : ContDiffAt ℝ 2 (fun y => R (l * (a y)^2) (S y * (S y)ᵀ)) z := by
    have hh := (contDiffAt_ringInverse ℝ (n := 2) hu.unit).comp z hA
    simpa only [Function.comp_def, R, Matrix.nonsing_inv_eq_ringInverse] using hh
  have hP : ContDiffAt ℝ 2 (fun y => P (l * (a y)^2) (S y * (S y)ᵀ)) z :=
    (gram_smooth hs).mul hR
  have h : ContDiffAt ℝ 2
      (fun y => hsDot (C y * (C y)ᵀ) (P (l * (a y)^2) (S y * (S y)ᵀ))) z := by
    simp only [hsDot_sum]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (entry_smooth (gram_smooth hc) i j).mul (entry_smooth hP i j)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hA.continuousAt (Units.isOpen.mem_nhds hu)] with y hy
  exact congrArg (hsDot (C y * (C y)ᵀ)) (P_gram (S := S y) hy).symm

end Operator

open scoped Matrix.Norms.Elementwise

theorem Ψ_scale_near (T : Matrix I J ℝ) (C : Matrix I K ℝ) (h : small l (ρ • T)) :
    ∀ᶠ x : Matrix I J ℝ × Matrix I K ℝ in 𝓝 (T,C),
      rarePotential l (ρ • x.1) x.2 = ρ^2 * Ψ l ρ x := by
  let f (x : Matrix I J ℝ × Matrix I K ℝ) := 1 - l • ((ρ • x.1) * (ρ • x.1)ᵀ)
  have hc : Continuous f := by unfold f; fun_prop
  have he : IsOpen {N : Matrix I I ℝ | IsUnit N} := by
    simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hx : f (T,C) ∈ {N : Matrix I I ℝ | IsUnit N} := unit_of_small h
  filter_upwards [hc.continuousAt (he.mem_nhds hx)] with x hu
  exact Ψ_scale x.1 x.2 hu

end Entangled.Spectral.PlaneRare
