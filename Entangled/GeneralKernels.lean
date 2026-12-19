module

public import Entangled.SymbolBounds
public import Entangled.RealWindows

/-!
# General kernels from Gaussian tests on finite tables

In the proof of the continuous graph bound, the coefficients of the Gaussian expansion
can be chosen separately at each center and positive scale. Their
uniform majorant depends on finitely many Schwartz seminorms, even
when the center and scale dependence is only measurable.

The remaining graph estimate is precisely RealWindows, a restricted
shifted Gaussian bound on real tables. The last theorem is conditional
on this estimate.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Set
open scoped ENNReal

namespace Transfer

/-- The spatial expansion of §6.3, uniform in the selected coordinates
and in the family. The constant multiplying B is chosen before B. -/
theorem spatialSeries_controlled (V : Type) [Fintype V] [DecidableEq V]
    {A : ℕ} (hA : 0 < A) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (P : Set V) (φ : Family V) (B : ℝ), 0 ≤ B →
      Admissible P φ → Controlled φ d B → SpatialSeries P φ A (C * B) := by
  obtain ⟨m,C,hC,hx⟩ := spatialSeries_of_symbols V hA
  obtain ⟨d,D,hD,hs⟩ := symbolBounds_of_controlled V m
  refine ⟨d,C * D,mul_nonneg hC hD,?_⟩
  intro P φ B hB had hc
  rw [mul_assoc]
  exact hx P φ _ (mul_nonneg hD hB) (hs P φ B hB had hc)

/-- The integrated convolution identity used by the graph proof. There
is no transversality condition or Gaussian response estimate in this lemma. -/
theorem expansion_bounded (V : Type) [Fintype V] [DecidableEq V]
    {A : ℕ} (hA : 0 < A) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (P : Set V) (φ : Family V) (B : ℝ), 0 ≤ B →
      Admissible P φ → Controlled φ d B →
      ∀ {E : Type} [Fintype E] (G : Graph V E) (L : Forms V) (F : E → Plane → ℂ),
        (∀ e, Measurable (F e)) → (∀ e u, ‖F e u‖ ≤ 1) →
        Expansion G P L φ F A (C * B) := by
  obtain ⟨d,C,hC,hs⟩ := spatialSeries_controlled V hA
  refine ⟨d,C,hC,?_⟩
  intro P φ B hB had hc E inst G L F hm hF
  exact expansion_of_spatialSeries G P L φ F hm hF hA (mul_nonneg hC hB)
    (hs P φ B hB had hc)

end Transfer

namespace ContinuousGrid

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The remaining restricted estimate chooses all constants before the
selection, support sets, table entries, variance and scale window. -/
def GaussianBound (G : Graph V E) (L : Forms V) : Prop :=
  letI : Nonempty E := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) G.many)
  ∃ c M k : ℝ, 0 ≤ c ∧ 0 ≤ M ∧ 0 < k ∧ ∀ P, Selected G P → RealWindows G P L c M k

/-- The full continuous graph bound from just the real finite-window
Gaussian estimate. No series or smooth approximation hypotheses remain. -/
theorem theoremTwo_of_real_windows (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → GaussianBound G L) :
    TheoremTwo G L p := by
  let : Nonempty E := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) G.many)
  apply theoremTwo_of_shift_tests
  intro ht hp
  obtain ⟨c,M,k,hc,hM,hk,hg⟩ := h ht hp
  obtain ⟨A,hA⟩ := exists_nat_gt c
  have ha : 0 < A := by exact_mod_cast hc.trans_lt hA
  obtain ⟨d,C,hC,hx⟩ := Transfer.expansion_bounded V ha
  refine ⟨c,2 ^ Fintype.card E * (Real.sqrt 2 ^ Fintype.card V * M),k,A,d,hc,
    by positivity,hk,hA,fun P hP => shift_of_real_windows G P L ht (hg P hP),?_⟩
  intro B hB
  refine ⟨C * B,mul_nonneg hC hB,?_⟩
  intro P _ φ had hc n m U hU
  exact hx P φ B hB had hc G L _ (values_measurable n m U) (values_le n m U hU)

end ContinuousGrid
end Entangled
