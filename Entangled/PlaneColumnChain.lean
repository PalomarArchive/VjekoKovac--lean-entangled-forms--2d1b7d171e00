module

public import Entangled.PlaneColumnJet

/-!
# A product of two factors of the square-root majorant

The outer function has bounded second derivative on the required ball
and vanishing first derivative at zero. The first and mixed derivatives
are therefore both quadratic in the local size of the inner function.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open Spectral Filter Matrix
open scoped Matrix.Norms.Elementwise Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem Jet.compose {f : Y → ℝ} (hf : ContDiff ℝ 2 f) {B a : ℝ} (hb : 0 ≤ B)
    {G : X → Y} {x : X} (he : ContDiffAt ℝ 2 (fun z => f (G z)) x)
    (h₁ : ∀ u, |fderiv ℝ f (G x) u| ≤ B * ‖G x‖ * ‖u‖)
    (h₂ : ∀ u v, |fderiv ℝ (fderiv ℝ f) (G x) u v| ≤ B * ‖u‖ * ‖v‖)
    {v u : X} (h : Jet (fun s t => G (x + s • v + t • u)) a) :
    |fderiv ℝ (fun z => f (G z)) x u| ≤ 2 * B * a^2 ∧
    |fderiv ℝ (fderiv ℝ (fun z => f (G z))) x v u| ≤ 2 * B * a^2 := by
  obtain ⟨d,D,e,hd,hD,he',h₀,h₃,h₄,h₅⟩ := h
  simp only [zero_smul,add_zero] at hd h₀
  let H (s : ℝ) := fderiv ℝ f (G (x + s • v)) (D s)
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ => f (G (x + s • v + t • u))) (H s) 0 :=
    hD.mono fun s hs => (hf.differentiable (by norm_num) (G (x + s • v))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs
      (by simp)
  have hk : HasDerivAt H (fderiv ℝ (fderiv ℝ f) (G x) d (D 0) +
      fderiv ℝ f (G x) e) 0 := by
    have hg := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      (G x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
    simpa only [H,Function.comp_def,zero_smul,add_zero] using hg.clm_apply he'
  have hu : HasDerivAt (fun t : ℝ => x + (0:ℝ) • v + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have ha := (norm_nonneg _).trans h₀
  have prod_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsa : s ≤ a) (hta : t ≤ a) :
      B * s * t ≤ B * a^2 := by
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hsa hta ht ha) hb
  constructor
  · have eq := ((he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hu (by simp)).unique hh.self_of_nhds
    rw [eq]
    simp only [H,zero_smul,add_zero]
    exact (h₁ _).trans ((prod_le (norm_nonneg _) (norm_nonneg _) h₀ h₄).trans
      (by nlinarith only [mul_nonneg hb (sq_nonneg a)]))
  rw [PlaneRare.hessian_plane he u v H hh hk]
  exact (abs_add_le _ _).trans ((add_le_add
    ((h₂ d _).trans (prod_le (norm_nonneg _) (norm_nonneg _) h₃ h₄))
    ((h₁ e).trans (prod_le (norm_nonneg _) (norm_nonneg _) h₀ h₅))).trans_eq (by ring))

theorem log_compose (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    {δ K : ℝ} (hd : 0 < δ) (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (G : X → Matrix I J ℝ) (x u v : X) (A : ℝ),
      0 ≤ A → A ≤ 2 →
      ContDiffAt ℝ 2 (fun z => potential δ (G z)) x →
      Jet (fun s t => G (x + s • v + t • u)) (K * Real.sqrt A) →
      |fderiv ℝ (fun z => potential δ (G z)) x u| ≤ B * A ∧
      |fderiv ℝ (fderiv ℝ (fun z => potential δ (G z))) x v u| ≤ B * A := by
  have hp : ContDiff ℝ 2 (potential δ : Matrix I J ℝ → ℝ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    refine potential_contDiffAt (F := id) hd ?_
    have he (i j) : ContDiffAt ℝ 2 (fun F : Matrix I J ℝ => F i j) x :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt
    intro i j
    simp only [id_eq, Matrix.mul_apply, transpose_apply]
    exact ContDiffAt.sum fun k _ => (he i k).mul (he j k)
  obtain ⟨B,hb,hc⟩ := potential_compact I J hd (K * Real.sqrt 2)
  refine ⟨2 * B * K^2, by positivity, fun G x u v A ha ha' he h => ?_⟩
  have hx : ‖G x‖ ≤ K * Real.sqrt A := by
    obtain ⟨_,_,_,_,_,_,h₀,_⟩ := h
    simpa using h₀
  obtain ⟨h₁,h₂⟩ := (hc (G x) (hx.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha') hk))).2
  have hu := Jet.compose hp hb he h₁ h₂ h
  rw [mul_pow, Real.sq_sqrt ha, ← mul_assoc] at hu
  exact hu

end Entangled.ContinuousGrid.Column
