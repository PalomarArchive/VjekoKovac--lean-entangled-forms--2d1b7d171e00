module

public import Entangled.PiFourier
public import Entangled.Transfer
public import Entangled.ShiftSymbol
public import Entangled.SpatialSeries
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# From a frequency partition to a spatial identity

In §6.3 the partial sums stabilise at each frequency. To pass to the
spatial side we use absolute summability in L¹ and uniqueness by testing
against smooth compactly supported functions. In particular there is no
pointwise inversion of an arbitrary L¹ function.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory FourierTransform Filter
open scoped FourierTransform SchwartzMap ENNReal Convolution Topology

variable {V : Type} [Fintype V]

section Uniqueness
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

private theorem pair_inverse (g : 𝓢(X, ℂ)) {f : X → ℂ} (hf : Integrable f) :
    (∫ x, g x • f x) = ∫ x, (𝓕⁻ g) x • (𝓕 f) x := by
  have h (v : 𝓢(X, ℂ)) : (∫ x, (𝓕 v) x • f x) = ∫ x, v x • (𝓕 f) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ X) (μ := volume)
      Real.continuous_fourierChar continuous_inner v.integrable hf
  specialize h (𝓕⁻ g)
  rwa [fourier_fourierInv_eq] at h

private theorem unique_fourier {f g : X → ℂ} (hf : Integrable f) (hg : Integrable g)
    (he : 𝓕 f = 𝓕 g) : ∀ᵐ x ∂volume, f x = g x := by
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable ?_
  intro u hu hcu
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ u) := hcu.comp_left rfl
  have h₂ := Complex.ofRealCLM.contDiff.comp hu
  let v := h₁.toSchwartzMap h₂
  have h : (∫ x, v x • f x) = ∫ x, v x • g x := by
    rw [pair_inverse v hf, pair_inverse v hg, he]
  simpa [v] using h

/-- Absolute L¹ summability and stabilization at each frequency give
the corresponding series equality almost everywhere in space. -/
theorem ae_hasSum_of_fourier (F : ℕ → X → ℂ) {g : X → ℂ} (hg : Integrable g)
    (hi : ∀ j, Integrable (F j)) (hs : Summable fun j => ∫ x, ‖F j x‖)
    (hfreq : ∀ ξ, ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range (n+1), (𝓕 (F j)) ξ) = (𝓕 g) ξ) :
    ∀ᵐ x ∂volume, HasSum (fun j => F j x) (g x) := by
  have hm (j : ℕ) : AEMeasurable (fun x => ‖F j x‖ₑ) volume := (hi j).1.enorm
  have hfin : (∫⁻ x, ∑' j, ‖F j x‖ₑ) < ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_lt_top
  have hsum : ∀ᵐ x ∂volume, Summable (fun j => F j x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin.ne] with x hx
    apply Summable.of_norm
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)
  let f := fun x => ∑' j, F j x
  have hf : Integrable f := by
    refine ⟨AEStronglyMeasurable.tsum (fun j => (hi j).1), ?_⟩
    exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) hfin
  have he : 𝓕 f = 𝓕 g := by
    funext ξ
    let B (j : ℕ) (x : X) := 𝐞 (-inner ℝ x ξ) • F j x
    have hB (j : ℕ) : Integrable (B j) := (Real.fourierIntegral_convergent_iff ξ).mpr (hi j)
    have hBs : Summable fun j => ∫ x, ‖B j x‖ := by simpa [B] using hs
    have h : HasSum (fun j => (𝓕 (F j)) ξ) ((𝓕 f) ξ) := by
      have ht : (∫ x, ∑' j, B j x) = 𝓕 f ξ := by
        rw [Real.fourier_eq]
        apply integral_congr_ae
        filter_upwards [hsum] with x hx
        simpa [B, f, Circle.smul_def] using
          (hx.hasSum.const_smul (𝐞 (-inner ℝ x ξ) : ℂ)).tsum_eq
      rw [← ht]
      exact hasSum_integral_of_summable_integral_norm hB hBs
    exact tendsto_nhds_unique (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.congr' ((hfreq ξ).mono fun _ h => h.symm))
  filter_upwards [hsum, unique_fourier hf hg he] with x hx hxe
  rw [← hxe]
  exact hx.hasSum

end Uniqueness

/-- Convolution with a scalar complex kernel in vertex coordinates. -/
theorem piFourier_convolution {f g : (V → ℝ) → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : V → ℝ) :
    piFourier (fun x => ∫ y, f y * g (x - y)) ξ = piFourier f ξ * piFourier g ξ := by
  let f' (x : EuclideanSpace ℝ V) := f (WithLp.ofLp x)
  let g' (x : EuclideanSpace ℝ V) := g (WithLp.ofLp x)
  have he (x : EuclideanSpace ℝ V) :
      (∫ y, f y * g (WithLp.ofLp x - y)) =
        (f' ⋆[ContinuousLinearMap.mul ℂ ℂ] g') x :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp V).integral_comp'
      (fun y => f y * g (WithLp.ofLp x - y))).symm
  have hf' : Integrable f' := (PiLp.volume_preserving_ofLp V).integrable_comp_of_integrable hf
  have hg' : Integrable g' := (PiLp.volume_preserving_ofLp V).integrable_comp_of_integrable hg
  unfold piFourier
  simp_rw [he]
  exact Real.fourier_mul_convolution_eq hf' hg' _

/-- Apply the uniqueness argument to a summable family of kernels
expressed in the vertex coordinates of the graph. -/
theorem ae_hasSum_of_piFourier (F : ℕ → (V → ℝ) → ℂ) {g : (V → ℝ) → ℂ}
    (hg : Integrable g) (hi : ∀ j, Integrable (F j))
    (hs : Summable fun j => ∫ x, ‖F j x‖)
    (hfreq : ∀ ξ, ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range (n+1), piFourier (F j) ξ) = piFourier g ξ) :
    ∀ᵐ x ∂volume, HasSum (fun j => F j x) (g x) := by
  let F' (j : ℕ) (x : EuclideanSpace ℝ V) := F j (WithLp.ofLp x)
  let g' (x : EuclideanSpace ℝ V) := g (WithLp.ofLp x)
  have hi' (j : ℕ) : Integrable (F' j) :=
    (PiLp.volume_preserving_ofLp V).integrable_comp_of_integrable (hi j)
  have hg' : Integrable g' := (PiLp.volume_preserving_ofLp V).integrable_comp_of_integrable hg
  have hs' : Summable fun j => ∫ x, ‖F' j x‖ := by
    refine hs.congr fun j => ?_
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp V).integral_comp'
      (fun x => ‖F j x‖)).symm
  have h := ae_hasSum_of_fourier F' hg' hi' hs' (fun ξ => hfreq (WithLp.ofLp ξ))
  exact (PiLp.volume_preserving_toLp V).quasiMeasurePreserving.ae h


open Classical

variable [DecidableEq V]

/-- The order on the Fourier pieces is fixed in advance. The auxiliary
function ψ is the Fourier transform of the mixed primitive in §6.3. -/
def SymbolBounds (P : Set V) (φ : Family V) (d : ℕ) (B : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ᵐ z ∂volume,
    ∃ (χ ψ : (V → ℝ) → ℂ) (b : ℕ → 𝓢(V → ℝ, ℂ)),
      (∀ᶠ v in 𝓝 0, χ v = 1) ∧
      (∀ w, piFourier (φ z T) w = Heat.symbol P.toFinset w * ψ w) ∧
      (∀ j v, b j v = Heat.coefficient P.toFinset χ ψ j v) ∧
      (∀ j, ∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n (b j) ≤ B * ((1:ℝ)/2)^j)

/-- The absolute L¹ convergence and the spatial identity in §6.3 follow
from the finite seminorm bounds and the algebraic partition of unity. -/
theorem spatialSeries_of_symbols (V : Type) [Fintype V] [DecidableEq V]
    {A : ℕ} (hA : 0 < A) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (P : Set V) (φ : Family V) (B : ℝ), 0 ≤ B →
      SymbolBounds P φ d B → SpatialSeries P φ A (C * B) := by
  obtain ⟨d,C,hC,hpiece⟩ := inverse_pieces V A
  refine ⟨d,C,hC,?_⟩
  intro P φ B hB hs T hT
  filter_upwards [hs T hT] with z hz
  obtain ⟨χ,ψ,g,hχ,hψ,hg,hbd⟩ := hz
  let b := rescaledCoeff T (fun j => ⇑(piInverse (g j)))
  obtain ⟨hm,hb⟩ := hpiece g B hB hbd T hT
  refine ⟨b,hm,hb,?_⟩
  have ht (j : ℕ) := partScale_pos j hT
  obtain ⟨hi,hsum⟩ := summable_of_taper hA hT (mul_nonneg hC hB) hm hb
  let F (j : ℕ) (x : V → ℝ) :=
    ∫ y, b j y * (kernel P (partScale j T) (x - y) : ℂ)
  have hiF (j : ℕ) : Integrable (F j) := piece_integrable P (ht j) (hi j)
  have hsumF : Summable (fun j => ∫ x, ‖F j x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => piece_norm_integral_le P (ht j) (hi j))
      (hsum.mul_right (Real.sqrt 2 ^ Fintype.card V))
  refine ae_hasSum_of_piFourier F
    ((((φ z T).integrable (μ := volume)).comp_smul (inv_ne_zero hT.ne')).smul (T ^ Fintype.card V)⁻¹) hiF hsumF ?_
  intro ξ
  have hmult (j : ℕ) : piFourier (F j) ξ = Heat.q P.toFinset (Heat.freq T ξ j) *
      Heat.coefficient P.toFinset χ ψ j (Heat.freq T ξ j) := by
    have hfreq : (partScale j T) • ξ = Heat.freq T ξ j := by
      simp only [partScale, Heat.freq, one_div]
    have hfb : piFourier (b j) ξ = g j ((partScale j T) • ξ) :=
      (piFourier_dilate (piInverse (g j)) (ht j) ξ).trans (piFourier_piInverse _ _)
    change piFourier (fun x => ∫ y, b j y *
      (kernel P (partScale j T) (x - y) : ℂ)) ξ = _
    rw [piFourier_convolution (hi j) (kernel_complex_integrable P (ht j)), hfb,
      piFourier_kernel P (ht j), hfreq, hg, mul_comm]
  simp_rw [hmult, piFourier_dilate (φ z T) hT]
  exact Heat.frequency_eventually P.toFinset hψ hχ T ξ

end Entangled.Transfer
