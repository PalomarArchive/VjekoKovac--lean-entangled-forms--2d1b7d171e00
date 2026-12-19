module

public import Entangled.Parameters

/-!
# Completed joint measurability in the continuous graph bound

A family measurable for the completion of the product measure has a
jointly Borel version. Select one Borel set of parameters of full measure
on which evaluations at a countable dense set agree with their measurable
versions. Keep the whole Schwartz function there and use zero elsewhere.
Continuity in the space variable then gives joint Borel evaluation, with
the same bounds and coordinate cancellations.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Joint evaluation is measurable for the completed Lebesgue product,
restricted to positive scales. Bounds and cancellations hold pointwise. -/
structure AdmissibleAE (P : Set V) (φ : Family V) : Prop where
  joint : AEMeasurable (fun u : (ℝ × Plane) × (V → ℝ) => φ u.1.2 u.1.1 u.2)
    (((volume.restrict (Ioi (0 : ℝ))).prod volume).prod volume)
  bounded : ∀ k n : ℕ, ∃ B : ℝ, ∀ z T, 0 < T → SchwartzMap.seminorm ℝ k n (φ z T) ≤ B
  cancel : ∀ z T, 0 < T → ∀ i ∈ P, ∀ v : V → ℝ,
    (∫ s : ℝ, φ z T (Function.update v i s)) = 0

def TheoremTwoAE (G : Graph V E) (L : Forms V) (p : E → ℝ) : Prop :=
  Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Set V, Selected G P →
    ∀ φ : Family V, AdmissibleAE P φ → Controlled φ d B →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C * normProduct p F volume

omit [DecidableEq V] in
/-- A common parameter set of full measure for a dense set of evaluations. -/
theorem evaluation_set {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (f : X → (V → ℝ) → ℂ)
    (hj : AEMeasurable (Function.uncurry f) (μ.prod volume))
    (hc : ∀ x, Continuous (f x)) :
    ∃ S : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧
      ∀ v, Measurable (S.indicator (fun x => f x v)) := by
  have ha : ∀ᵐ v ∂volume, AEMeasurable (fun x => f x v) μ :=
    hj.aestronglyMeasurable.prodMk_right.mono fun _ hv => hv.aemeasurable
  obtain ⟨A,hA,hcount,hdense⟩ := (Measure.dense_of_ae ha).exists_countable_dense_subset
  have hm (v) (hv : v ∈ A) : AEMeasurable (fun x => f x v) μ := hA hv
  have he : ∀ᵐ x ∂μ, ∀ v, ∀ hv : v ∈ A, f x v = (hm v hv).mk (fun y => f y v) x :=
    (ae_ball_iff hcount).mpr fun v hv => (hm v hv).ae_eq_mk
  obtain ⟨T,ht,hT,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have heval (v) (hv : v ∈ A) : Measurable (Tᶜ.indicator (fun x => f x v)) := by
    have hu : Tᶜ.indicator (fun x => f x v) = Tᶜ.indicator ((hm v hv).mk (fun y => f y v)) := by
      ext1 x
      by_cases hx : x ∈ Tᶜ
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        exact (not_not.mp (mt (@ht x) hx)) v hv
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rw [hu]
    exact (hm v hv).measurable_mk.indicator hT.compl
  refine ⟨Tᶜ, by simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using hzero, ?_⟩
  intro v
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense v)
  refine measurable_of_tendsto_metrizable (fun n => heval (w n) (hw n)) ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : x ∈ Tᶜ
  · simp only [indicator_of_mem hx]
    exact ((hc x).tendsto v).comp hlim
  · simp only [indicator_of_notMem hx]
    exact tendsto_const_nhds

variable {P : Set V} {φ ψ : Family V}

/-- The Borel version equals the entire kernel at almost every parameter
pair, hence preserves the cancellations in every selected coordinate. -/
theorem AdmissibleAE.version (h : AdmissibleAE P φ) :
    ∃ ψ : Family V, Admissible P ψ ∧
      (∀ d B, 0 ≤ B → Controlled φ d B → Controlled ψ d B) ∧
      ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Plane), φ q.2 q.1 = ψ q.2 q.1 := by
  classical
  let μ : Measure (ℝ × Plane) := (volume.restrict (Ioi 0)).prod volume
  obtain ⟨S,hS,he⟩ := evaluation_set (μ := μ)
    (fun q v => φ q.2 q.1 v) h.joint (fun q => (φ q.2 q.1).continuous)
  let ψ : Family V := fun z T => if (T,z) ∈ S then φ z T else 0
  have hm (v : V → ℝ) : Measurable (fun q : ℝ × Plane => ψ q.2 q.1 v) := by
    convert he v using 1
    ext1 q
    by_cases hq : q ∈ S <;> simp [ψ, hq]
  have hj : Measurable (fun u : (V → ℝ) × (ℝ × Plane) => ψ u.2.2 u.2.1 u.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun v (q : ℝ × Plane) => ψ q.2 q.1 v) (fun q => (ψ q.2 q.1).continuous) hm
  refine ⟨ψ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hj.comp (measurable_snd.snd.prodMk
      ((measurable_subtype_coe.comp measurable_snd.fst).prodMk measurable_fst))
  · intro k n
    obtain ⟨C,hC⟩ := h.bounded k n
    refine ⟨max C 0, fun z T ht => ?_⟩
    unfold ψ
    split
    · exact (hC z T ht).trans (le_max_left _ _)
    · rw [map_zero]
      exact le_max_right _ _
  · intro z T ht i hi v
    by_cases hx : (T,z) ∈ S
    · simpa only [ψ, ite_eq_left hx] using h.cancel z T ht i hi v
    · simp [ψ, hx]
  · intro k C hC hu i hi j hj z T ht
    unfold ψ
    split
    · exact hu i hi j hj z T ht
    · rwa [map_zero]
  · exact hS.mono fun q hq => (ite_eq_left hq).symm

omit [DecidableEq V] in
theorem scaleCost_ae_eq (G : Graph V E) (L : Forms V) (F : E → Plane → ℂ)
    (h : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Plane),
      φ q.2 q.1 = ψ q.2 q.1) :
    scaleCost G L φ F =ᵐ[volume.restrict (Ioi 0)] scaleCost G L ψ F := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with T ht
  apply lintegral_congr_ae
  filter_upwards [ht] with z hz
  change φ z T = ψ z T at hz
  have he : localForm G L φ F z T = localForm G L ψ F z T := by
    funext x
    rw [localForm, localForm, hz]
  rw [he]

/-- For almost every positive scale the integrand in the centre variable
is Lebesgue measurable, even if the original family has only completed
joint measurability. -/
theorem AdmissibleAE.measurable_centers (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (h : AdmissibleAE P φ) :
    ∀ᵐ T ∂volume.restrict (Ioi 0),
      AEMeasurable (fun z => absIntegral volume (localForm G L φ F z T)) volume := by
  obtain ⟨ψ,hψ,_,he⟩ := h.version
  filter_upwards [Measure.ae_ae_of_ae_prod he, ae_restrict_mem measurableSet_Ioi] with T hT ht'
  have hm : Measurable (fun z => absIntegral volume (localForm G L ψ F z T)) :=
    (measurable_local_cost G L ht F hF hψ).comp
      (measurable_const (a := (⟨T,ht'⟩ : Ioi (0 : ℝ))) |>.prodMk measurable_id)
  refine hm.aemeasurable.congr ?_
  filter_upwards [hT] with z hz
  change φ z T = ψ z T at hz
  have heq : localForm G L φ F z T = localForm G L ψ F z T := by
    funext x
    rw [localForm, localForm, hz]
  rw [heq]

theorem AdmissibleAE.measurable_scales (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (h : AdmissibleAE P φ) :
    AEMeasurable (fun T => scaleCost G L φ F T * ENNReal.ofReal T⁻¹)
      (volume.restrict (Ioi 0)) := by
  obtain ⟨ψ,hψ,_,he⟩ := h.version
  refine (measurable_scale_integrand G L ht F hF hψ).congr ?_
  filter_upwards [scaleCost_ae_eq G L F he] with T hT
  rw [hT]

theorem theoremTwoAE_of_theoremTwo (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : TheoremTwo G L p) : TheoremTwoAE G L p := by
  intro ht hp
  obtain ⟨k,hk⟩ := h ht hp
  refine ⟨k, fun C hC => ?_⟩
  obtain ⟨M,hM,hu⟩ := hk C hC
  refine ⟨M,hM, fun P hs φ hφ hf F hF => ?_⟩
  obtain ⟨ψ,hψ,hb,he⟩ := hφ.version
  have hcost : continuousCost G L φ F (Ioi 0) = continuousCost G L ψ F (Ioi 0) := by
    apply lintegral_congr_ae
    filter_upwards [scaleCost_ae_eq G L F he] with T hT
    rw [hT]
  rw [hcost]
  exact hu P hs ψ hψ (hb k C hC hf) F hF

end Entangled
