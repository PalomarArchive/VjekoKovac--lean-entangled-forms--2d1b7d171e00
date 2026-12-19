module

public import Entangled.PlaneColumn

/-!
# Integral form of the separation of the row in §6.2

The measure can include the normalizer, Gaussian shifts and scale
weight. In particular its total mass need not be finite. All heat
hypotheses include integrability of the signed combination. The
nonnegative row is proved integrable by domination.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open Finset MeasureTheory

variable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {r : V} {w Q : Ω → V → V → ℝ} {M A C : ℝ}

/-- The output of the signed heat estimate. -/
structure Budget (μ : Measure Ω) (r : V) (w Q : Ω → V → V → ℝ) (M : ℝ) : Prop where
  integrable : Integrable (fun x => heat r (w x) (Q x)) μ
  bound : (∫ x, heat r (w x) (Q x) ∂μ) ≤ M

/-- The nonnegative diagonal bounds, also used for the auxiliary edges. -/
structure Diagonal (μ : Measure Ω) (f : Ω → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  integrable : Integrable f μ
  bound : (∫ x, f x ∂μ) ≤ A

omit [DecidableEq V] in
theorem Diagonal.total {s : Finset V} {b : V → Ω → ℝ}
    (h : ∀ i ∈ s, Diagonal μ (b i) A) :
    Diagonal μ (fun x => ∑ i ∈ s, b i x) (s.card * A) := by
  refine ⟨?_, integrable_finsetSum s (fun i hi => (h i hi).integrable), ?_⟩
  · have hh : ∀ᵐ x ∂μ, ∀ i ∈ s, 0 ≤ b i x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => (h i hi).nonneg
    exact hh.mono fun _ hx => sum_nonneg hx
  · rw [integral_finsetSum s (fun i hi => (h i hi).integrable), ← nsmul_eq_mul]
    exact sum_le_card_nsmul s _ _ (fun i hi => (h i hi).bound)

theorem Diagonal.of_majorant {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hfg : ∀ᵐ x ∂μ, f x ≤ g x)
    (hg : Integrable g μ) (ha : (∫ x, g x ∂μ) ≤ A) : Diagonal μ f A := by
  have hh : Integrable f μ := hg.mono_nonneg hf hn hfg
  exact ⟨hn, hh, (integral_mono_ae hh hg hfg).trans ha⟩

theorem Budget.single_edge (h : Budget μ r w Q M) (k : V)
    (hf : AEStronglyMeasurable (fun x => Q x k k) μ)
    (hq : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Q x i i)
    (hz : ∀ᵐ x ∂μ, ∀ i j, i ≠ r → j ≠ r → i ≠ j → Q x i j = 0) :
    Diagonal μ (fun x => Q x k k) (2 * M) := by
  refine Diagonal.of_majorant hf (hq.mono fun _ hx => hx k) ?_
    (h.integrable.const_mul 2) ?_
  · filter_upwards [hq,hz] with x hx hy
    exact single r (w x) (Q x) hx hy k
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.bound zero_le_two

/-- The cost term absorbs the negative part of the column expression,
after using any available positive column Hessians. -/
theorem Budget.absorb (h : Budget μ r w Q M) {cost : Ω → ℝ} (hc : 0 ≤ C)
    (hd : Diagonal μ cost A)
    (hf : AEStronglyMeasurable (fun x => Q x r r) μ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ Q x r r)
    (hcol : ∀ᵐ x ∂μ, -(C * cost x) ≤
      (∑ i ∈ univ.erase r, Q x i i)/2 + cross r (w x) (Q x)) :
    Diagonal μ (fun x => Q x r r) (2 * (M + C * A)) := by
  refine Diagonal.of_majorant (g := fun x => 2 * (heat r (w x) (Q x) + C * cost x))
    hf hq ?_ ((h.integrable.add (hd.integrable.const_mul C)).const_mul 2) ?_
  · filter_upwards [hcol] with x hx
    rw [diagonal_split]
    linarith only [hx]
  · rw [integral_const_mul, integral_add h.integrable (hd.integrable.const_mul _),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add h.bound (mul_le_mul_of_nonneg_left hd.bound hc)) zero_le_two

end Entangled.ContinuousGrid.Column
