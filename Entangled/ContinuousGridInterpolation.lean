module

public import Entangled.ContinuousGridExtend
public import Entangled.ContinuousGridLimit

/-!
# Interpolation for sampled inputs

As in GridRestriction.lean, transport a multilinear map to a finite space by a
measure-preserving map. The interpolation constant is chosen before the
space, so the estimate survives passage to increasingly fine meshes.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Finset
open scoped ENNReal

variable {E : Type} [Fintype E] [Nonempty E]

abbrev BoxLp (n : ℕ) (p : E → ℝ) (i : E) : Type := Lp ℂ (ENNReal.ofReal (p i)) (onBox n)

theorem grid_interpolation {p : E → ℝ} (hp : Holder p)
    [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))] {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (n : ℕ) (Y : Type) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
      (X : Type) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (μ : Measure X) [IsFiniteMeasure μ] (r : Plane → X) (_ : MeasurePreserving r (onBox n) μ)
      (T : ContinuousMultilinearMap ℝ (BoxLp n p) Y) (A : ℝ), 0 ≤ A →
      (∀ (S : E → Finset X), (∀ i, (S i).Nonempty) →
        ∀ (U : E → X → ℂ), (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
        ∀ (m : ∀ i, BoxLp n p i), (∀ i, (U i ∘ r) =ᵐ[onBox n] m i) →
        ‖T m‖ ≤ A * restrictedCost C (fun i => ∑ x ∈ S i, μ.real {x})) →
      ∀ (U : E → X → ℂ) (hU : Inputs p (fun i => U i ∘ r) (onBox n)),
        ‖T (fun i => (hU i).toLp _)‖ ≤ A * B * ∏ i, ‖(hU i).toLp _‖ := by
  classical
  have ht : ∑ i, (p i)⁻¹ = 1 := by simpa only [one_div] using hp.total
  obtain ⟨B,hB,hT⟩ := lpRestrictedToStrong.{0,0,0,0} p hp.interior ht hC
  refine ⟨B,hB,?_⟩
  intro n Y _ _ X _ _ _ μ _ r h T A hA hR U hU
  let R (i : E) : Lp ℂ (ENNReal.ofReal (p i)) μ →ₗᵢ[ℝ] BoxLp n p i :=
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
  exact hT X μ ℂ Y T' A hA hres m


open Filter
open scoped Topology SchwartzMap

omit [Nonempty E] in
/-- Passing from sampled smooth inputs to all original edge Lᵖ spaces.
The same constant must work for all sampling levels. -/
theorem via_samples (N : ℕ) {Y : Type} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : E → ℝ} (hp : Holder p) [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))]
    (T : ContinuousMultilinearMap ℝ (BoxLp N p) Y) (C : ℝ)
    (r : ℕ → Plane → Plane) (hm : ∀ n, Measurable (r n))
    (ht : ∀ᵐ x ∂(onBox N), Tendsto (fun n => r n x) atTop (𝓝 x))
    (h : ∀ (g : E → 𝓢(Plane,ℂ)) (n : ℕ) (hg : Inputs p (fun i => (g i) ∘ r n) (onBox N)),
      ‖T (fun i => (hg i).toLp _)‖ ≤ C * ∏ i, ‖(hg i).toLp _‖)
    (m : ∀ i, BoxLp N p i) : ‖T m‖ ≤ C * ∏ i, ‖m i‖ := by
  let j (i : E) (g : 𝓢(Plane, ℂ)) : BoxLp N p i :=
    SchwartzMap.toLpCLM ℝ ℂ (ENNReal.ofReal (p i)) (onBox N) g
  have hd : DenseRange (Pi.map j) :=
    DenseRange.piMap fun i => SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have hc : IsClosed {v | ‖T v‖ ≤ C * ∏ i, ‖v i‖} :=
    isClosed_le T.cont.norm
      (continuous_const.mul (continuous_finsetProd Finset.univ (fun i _ => (continuous_apply i).norm)))
  apply hd.induction_on (p := fun v => ‖T v‖ ≤ C * ∏ i, ‖v i‖) m hc
  intro g
  have hg (n : ℕ) : Inputs p (fun i => (g i) ∘ r n) (onBox N) :=
    fun i => sample_memLp N (g i) (hm n) _
  let f (n : ℕ) (i : E) : BoxLp N p i := (hg n i).toLp _
  have hf : Tendsto f atTop (𝓝 (Pi.map j g)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact sample_limit N (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hp.interior i))).ne'
      ENNReal.ofReal_ne_top (g i) r hm ht
  exact hc.mem_of_tendsto hf (Eventually.of_forall fun n => h g n (hg n))

end Entangled.ContinuousGrid
