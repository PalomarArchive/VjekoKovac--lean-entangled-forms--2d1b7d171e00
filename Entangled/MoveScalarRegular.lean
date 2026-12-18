module

public import Entangled.MoveCone

/-!
# Simultaneous regularity of the weights at shifted centres

At almost every scale, the two endpoint envelopes on each cell and the
normalizer are differentiable for almost every point on the centre plane.
Transversality pulls these statements back to the original plane. The
null set of scales is independent of the shift, and the null set of plane
points is independent of the velocity.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Set MeasureTheory ContinuousGrid Cone

variable {m : ℕ} {τ : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}

private theorem at_ae {ι : Type} [Fintype ι] {f : ℝ × (ι → ℝ) → ℝ}
    {d : ℕ} {a b : ℝ} (hf : Control f d a b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ p ∂volume, At f t p := by
  have h := hf.ae_differentiable_envelope
  rw [Measure.volume_eq_prod] at h
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h),
    ae_restrict_mem measurableSet_Ioi] with t ht ht'
  filter_upwards [ht] with p hp
  exact hp ht'

private theorem endpoint_at_ae (n : ℕ) (hτ : τ ∈ Icc (0:ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x : ℝ ∂volume,
      ∀ i, At (endpointData n τ U i) t (fun _ => x) := by
  filter_upwards [ae_all_iff.mpr (fun i => at_ae (endpoint_control n hτ hU i))] with t ht
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae
    (ae_all_iff.mpr ht)

/-- Regularity for a nonnegative table. Both one-coordinate families
are evaluated on the *opposite* coordinate, as in the envelope definitions. -/
theorem regular_ae (n : ℕ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ p : Plane ∂volume,
      Regular n τ U t p.1 p.2 := by
  have hτ' := Ioc_subset_Icc_self hτ
  have hu : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  filter_upwards [at_ae (normal_control n hτ' hU), endpoint_at_ae n hτ' hU,
    endpoint_at_ae n hτ' hu] with t hc hl hr
  have h₁ : QuasiMeasurePreserving (@Prod.fst ℝ ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst
  have h₂ : QuasiMeasurePreserving (@Prod.snd ℝ ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd
  filter_upwards [((volume_preserving_finTwoArrow ℝ).symm _).quasiMeasurePreserving.ae hc,
    h₂.ae hl, h₁.ae hr] with p hp hl' hr'
  exact ⟨hp, hl', hr'⟩

/-- After pullback by the transverse edge map at each scale. -/
theorem regular_shift_ae {V E : Type} [Fintype E] (G : Graph V E) (L : Forms V)
    (hL : Transverse G L) (e : E) (n : ℕ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y : V → ℝ, ∀ᵐ z ∂volume,
      Regular n τ U t ((center L z + y) (G.left e)) ((center L z + y) (G.right e)) := by
  filter_upwards [regular_ae n hτ hU] with t ht y
  let g (z : Plane) := edge G e (coord L 1 z y)
  have hg : QuasiMeasurePreserving g volume volume := by
    refine ⟨(measurable_edge G e).comp ((measurable_center L).add_const _), ?_⟩
    rw [show volume.map g = jac G L e • volume from affine_edge_map G L hL 1 y e]
    exact Measure.smul_absolutelyContinuous
  simpa only [g, edge, coord, one_smul] using hg.ae ht

end Entangled.Motion
