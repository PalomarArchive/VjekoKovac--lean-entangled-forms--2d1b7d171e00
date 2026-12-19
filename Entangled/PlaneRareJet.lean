module

public import Entangled.PlaneColumnJet
public import Entangled.PlaneRareLine

/-!
# The local chain estimate with a scale factor

Adapt the product calculation of Column.Jet.compose to a function only
known to be smooth near the relevant pair. The extracted factor c is
constant in the two directions of mass variation.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column.Jet
open Spectral Filter Matrix
open scoped Matrix.Norms.Elementwise Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B K c : ℝ}

theorem divide {G : ℝ → ℝ → X} {ρ : ℝ} (h : Jet G (K * ρ)) (hρ : 0 < ρ) :
    Jet (fun s u => ρ⁻¹ • G s u) K := by
  obtain ⟨d,D,e,hd,hD,he,h₀,h₁,h₂,h₃⟩ := h
  have hn {x : X} (hx : ‖x‖ ≤ K * ρ) : ‖ρ⁻¹ • x‖ ≤ K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ]
    exact hx.trans_eq (mul_comm _ _)
  exact ⟨_, fun s => ρ⁻¹ • D s, _, hd.const_smul _,
    hD.mono (fun _ hs => hs.const_smul _), he.const_smul _, hn h₀, hn h₁, hn h₂, hn h₃⟩

theorem pair {F : ℝ → ℝ → X} {G : ℝ → ℝ → Y} (h : Jet F K) (g : Jet G K) :
    Jet (fun s u => (F s u,G s u)) K := by
  obtain ⟨d,D,e,hd,hD,he,h₀,h₁,h₂,h₃⟩ := h
  obtain ⟨q,Q,r,hq,hQ,hr,h₄,h₅,h₆,h₇⟩ := g
  refine ⟨_, fun s => (D s,Q s), _, hd.prodMk hq,
    (hD.and hQ).mono (fun _ hs => hs.1.prodMk hs.2), he.prodMk hr, ?_⟩
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨⟨h₀,h₄⟩, ⟨h₁,h₅⟩, ⟨h₂,h₆⟩, ⟨h₃,h₇⟩⟩

theorem compose_scaled {f g : Y → ℝ} {G : X → Y} {x u v : X}
    (hc : 0 ≤ c) (hb : 0 ≤ B)
    (hscale : ∀ᶠ y in 𝓝 (G x), g y = c * f y)
    (hf : ContDiffAt ℝ 2 f (G x))
    (he : ContDiffAt ℝ 2 (fun z => g (G z)) x)
    (h₁ : ∀ z, |fderiv ℝ f (G x) z| ≤ B * ‖z‖)
    (h₂ : ∀ z w, |fderiv ℝ (fderiv ℝ f) (G x) z w| ≤ B * ‖z‖ * ‖w‖)
    (h : Jet (fun s t => G (x + s • v + t • u)) K) :
    |fderiv ℝ (fun z => g (G z)) x u| ≤ (B*K*K + B*K) * c ∧
    |fderiv ℝ (fderiv ℝ (fun z => g (G z))) x v u| ≤ (B*K*K + B*K) * c := by
  obtain ⟨d,D,e,hd,hD,he',h₀,h₃,h₄,h₅⟩ := h
  simp only [zero_smul, add_zero] at hd h₀
  let H (s : ℝ) := fderiv ℝ f (G (x + s • v)) (D s)
  have ht := hd.continuousAt.tendsto
  simp only [zero_smul, add_zero] at ht
  have hh : ∀ᶠ s in 𝓝 (0:ℝ),
      HasDerivAt (fun t : ℝ => g (G (x + s • v + t • u))) (c * H s) 0 := by
    filter_upwards [hD, ht.eventually (hf.eventually (by norm_num)),
      ht.eventually hscale.eventually_nhds] with s hD' hf' hloc
    have hu := hD'.continuousAt.tendsto
    simp only [zero_smul, add_zero] at hu
    have hv := (hf'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hD' (by simp)
    exact (hv.const_mul c).congr_of_eventuallyEq (hu.eventually hloc)
  have hk : HasDerivAt H (fderiv ℝ (fderiv ℝ f) (G x) d (D 0) +
      fderiv ℝ f (G x) e) 0 := by
    have hg := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
    simpa only [H, Function.comp_def, zero_smul, add_zero] using hg.clm_apply he'
  have hu : HasDerivAt (fun t : ℝ => x + (0:ℝ) • v + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hK := (norm_nonneg _).trans h₀
  constructor
  · have eq := ((he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hu (by simp)).unique hh.self_of_nhds
    rw [eq, abs_mul, abs_of_nonneg hc, mul_comm _ c]
    simp only [H, zero_smul, add_zero]
    exact mul_le_mul_of_nonneg_left ((h₁ _).trans
      ((mul_le_mul_of_nonneg_left h₄ hb).trans (le_add_of_nonneg_left (by positivity)))) hc
  rw [PlaneRare.hessian_plane he u v (fun s => c * H s) hh (hk.const_mul c),
    abs_mul, abs_of_nonneg hc, mul_comm _ c]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (abs_add_le _ _).trans (add_le_add
    ((h₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hb) h₄
      (norm_nonneg _) (by positivity)))
    ((h₁ _).trans (mul_le_mul_of_nonneg_left h₅ hb)))

end Entangled.ContinuousGrid.Column.Jet
