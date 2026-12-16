module

public import Entangled.ContinuousPair
public import Entangled.SquareLp

@[expose] public section

/-! An all-scale estimate for fixed products on two disjoint edges. -/
noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal

theorem pair_all_scales (ψ χ : 𝓢(Plane, ℂ))
    (hψ : (∫ x, ψ x) = 0) (hχ : (∫ x, χ x) = 0) :
    (∃ K : 𝓢((Bool × Bool) → ℝ, ℂ), PairKernel (fun _ _ => K) ψ χ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Family (Bool × Bool), PairKernel φ ψ χ →
    ∀ f g : Plane → ℂ, MemLp f 2 volume → MemLp g 2 volume →
      continuousCost pairGraph pairForms φ (pairData f g) (Ioi 0) ≤
        ENNReal.ofReal C * (eLpNorm f 2 volume * eLpNorm g 2 volume) := by
  refine ⟨exists_pairKernel ψ χ, Real.sqrt (Square.cost (Square.euclidean ψ)) *
    Real.sqrt (Square.cost (Square.euclidean χ)), by positivity, ?_⟩
  intro φ hφ f g hf hg
  rw [pair_cost_lp φ f g ψ χ hf hg hφ]
  exact Square.pair_L2 f g hf hg ψ χ hψ hχ

end Entangled
