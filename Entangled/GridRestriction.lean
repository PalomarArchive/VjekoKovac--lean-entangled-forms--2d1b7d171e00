module

public import Entangled.DyadicReduction
public import Entangled.GridCellsBase

/-!
# Interpolation for sampled inputs

Transport the signed multilinear form to a finite probability space by a
measure-preserving map. The interpolation constant is chosen before the
space, so the estimate survives passage to increasingly fine meshes.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open MeasureTheory Set Finset
open scoped ENNReal

variable {E : Type} [Fintype E] [Nonempty E]

theorem grid_interpolation {p : E → ℝ} (hp : Holder p)
    [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))] {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (X : Type) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (μ : Measure X) [IsFiniteMeasure μ] (r : Plane → X) (_ : MeasurePreserving r square μ)
      (T : ContinuousMultilinearMap ℝ (InputSpace p) ℝ) (A : ℝ), 0 ≤ A →
      (∀ (S : E → Finset X), (∀ i, (S i).Nonempty) →
        ∀ (U : E → X → ℂ), (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
        ∀ (m : ∀ i, InputSpace p i), (∀ i, (U i ∘ r) =ᵐ[square] m i) →
        ‖T m‖ ≤ A * restrictedCost C (fun i => ∑ x ∈ S i, μ.real {x})) →
      ∀ (U : E → X → ℂ) (hU : Inputs p (fun i => U i ∘ r) square),
        ‖T (fun i => (hU i).toLp _)‖ ≤ A * B * ∏ i, ‖(hU i).toLp _‖ := by
  classical
  have ht : ∑ i, (p i)⁻¹ = 1 := by simpa only [one_div] using hp.total
  obtain ⟨B,hB,hT⟩ := lpRestrictedToStrong.{0,0,0,0} p hp.interior ht hC
  refine ⟨B,hB,?_⟩
  intro X _ _ _ μ _ r h T A hA hR U hU
  let R (i : E) : Lp ℂ (ENNReal.ofReal (p i)) μ →ₗᵢ[ℝ] InputSpace p i :=
    Lp.compMeasurePreservingₗᵢ ℝ r h
  let T' := T.compContinuousLinearMap (fun i => (R i).toContinuousLinearMap)
  have he (S : Set X) : μ.real S = ∑ x ∈ S.toFinset, μ.real {x} := by
    have hu : S = ⋃ x ∈ S.toFinset, ({x} : Set X) := by ext x; simp
    conv_lhs => rw [hu]
    exact measureReal_biUnion_finset (fun _ _ _ _ hn => Set.disjoint_singleton.mpr hn)
      (fun _ _ => measurableSet_singleton _)
  have hres (S : E → Set X) (g : ∀ i, Lp ℂ (ENNReal.ofReal (p i)) μ)
      (hg : ∀ i, SimplePiece (g i) (S i)) :
      ‖T' g‖ ≤ A * restrictedCost C (fun i => μ.real (S i)) := by
    choose H heq hb hz using fun i => (hg i).2.2.2
    have hne (i : E) : (S i).toFinset.Nonempty :=
      Set.toFinset_nonempty.mpr (nonempty_of_measure_ne_zero (hg i).2.1)
    simp_rw [he (S _)]
    refine hR _ hne (fun i => H i) hb (fun i x hx => hz i x (by simpa using hx))
      (fun i => R i (g i)) ?_
    intro i
    exact (h.quasiMeasurePreserving.ae_eq_comp (heq i)).trans
      (Lp.coeFn_compMeasurePreserving (g i) h).symm
  have hm (i : E) : MemLp (U i) (ENNReal.ofReal (p i)) μ := by
    obtain ⟨M,hM⟩ := (Set.finite_range (fun x => ‖U i x‖)).bddAbove
    exact MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable M
      (ae_of_all _ fun x => hM ⟨x, rfl⟩)
  let m := fun i => (hm i).toLp _
  have hx (i : E) : (hU i).toLp _ = R i (m i) := by
    apply Lp.ext
    exact ((hU i).coeFn_toLp.trans
      (h.quasiMeasurePreserving.ae_eq_comp (hm i).coeFn_toLp).symm).trans
      (Lp.coeFn_compMeasurePreserving (m i) h).symm
  simp_rw [hx, LinearIsometry.norm_map]
  exact hT X μ ℂ ℝ T' A hA hres m

end Entangled.Grid
