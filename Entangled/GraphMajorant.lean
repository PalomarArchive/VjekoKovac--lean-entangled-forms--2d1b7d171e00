module

public import Entangled.PlaneColumnIntegral

/-!
# Measurable upper bounds for spectral summation

The spectral estimates are pointwise. Only an integrable upper bound
is used when applying Tonelli, so the proof never needs a measurable
choice of left or right singular vectors.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a b k : ℝ}

def Majorant (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ F, Column.Diagonal μ F a ∧ ∀ x, f x ≤ F x

namespace Majorant

theorem of_diagonal (h : Column.Diagonal μ f a) : Majorant μ f a :=
  ⟨f, h, fun _ => le_rfl⟩

theorem mono (h : Majorant μ f a) (hab : a ≤ b) : Majorant μ f b := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F, ⟨hF.nonneg, hF.integrable, hF.bound.trans hab⟩, h⟩

theorem le (h : Majorant μ f a) (hg : ∀ x, g x ≤ f x) : Majorant μ g a := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF,fun x => (hg x).trans (h x)⟩

theorem add (h : Majorant μ f a) (j : Majorant μ g b) :
    Majorant μ (fun x => f x + g x) (a+b) := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨G,hG,j⟩ := j
  refine ⟨fun x => F x + G x, ⟨?_,hF.integrable.add hG.integrable,?_⟩,
    fun x => add_le_add (h x) (j x)⟩
  · filter_upwards [hF.nonneg,hG.nonneg] with x hx hy using add_nonneg hx hy
  rw [integral_add hF.integrable hG.integrable]
  exact add_le_add hF.bound hG.bound

theorem mul (h : Majorant μ f a) (hk : 0 ≤ k) :
    Majorant μ (fun x => k * f x) (k*a) := by
  obtain ⟨F,hF,h⟩ := h
  refine ⟨fun x => k * F x, ⟨hF.nonneg.mono fun _ hx => mul_nonneg hk hx,
    hF.integrable.const_mul k,?_⟩,fun x => mul_le_mul_of_nonneg_left (h x) hk⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hF.bound hk

theorem ennreal (h : Majorant μ f a) :
    ∃ F : Ω → ℝ≥0∞, AEMeasurable F μ ∧ (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal a ∧
      ∀ x, ENNReal.ofReal (f x) ≤ F x := by
  obtain ⟨F,hF,h⟩ := h
  refine ⟨fun x => ENNReal.ofReal (F x), hF.integrable.aemeasurable.ennreal_ofReal,
    ?_, fun x => ENNReal.ofReal_le_ofReal (h x)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF.integrable hF.nonneg]
  exact ENNReal.ofReal_le_ofReal hF.bound

end Majorant
end Entangled.ContinuousGrid
