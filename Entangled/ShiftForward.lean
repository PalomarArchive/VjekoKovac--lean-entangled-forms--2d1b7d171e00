module

public import Entangled.PiFourier
public import Entangled.GreenOps

/-!
# The Fourier transform of the original Schwartz kernel

These facts hold for each individual Schwartz function. Coordinate
cancellation makes its Fourier transform vanish on the corresponding
hyperplane. The transform is a continuous linear map in the Schwartz
topology, so every finite list of seminorms on the transform requires
only a finite list on the input.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory Real
open scoped FourierTransform SchwartzMap NNReal

variable {V : Type} [Fintype V]

/-- Fourier transform transported to product coordinates. -/
def piForward : 𝓢(V → ℝ, ℂ) →L[ℝ] 𝓢(V → ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv V ℝ).symm ∘L
    FourierTransform.fourierCLM ℝ 𝓢(EuclideanSpace ℝ V, ℂ) ∘L
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv V ℝ)

theorem piForward_apply (f : 𝓢(V → ℝ, ℂ)) (ξ : V → ℝ) :
    piForward f ξ = piFourier f ξ := by
  let G : 𝓢(EuclideanSpace ℝ V, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv V ℝ) f
  change 𝓕 G (WithLp.toLp 2 ξ) = 𝓕 (⇑G) (WithLp.toLp 2 ξ)
  rw [SchwartzMap.fourier_coe]

/-- A continuous linear map on Schwartz functions preserves the finite
order of dependence required in the continuous graph bound. -/
theorem clm_finite_order (L : 𝓢(V → ℝ, ℂ) →L[ℝ] 𝓢(V → ℝ, ℂ)) (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n f ≤ B) →
      ∀ k ≤ M, ∀ n ≤ M, SchwartzMap.seminorm ℝ k n (L f) ≤ C * B := by
  let p := schwartzSeminormFamily ℝ (V → ℝ) ℂ
  have hp := schwartz_withSeminorms ℝ (V → ℝ) ℂ
  let q := (Finset.Iic (M,M)).sup p
  have hq : Continuous q :=
    Seminorm.continuous_finsetSup fun i _ => hp.continuous_seminorm i
  obtain ⟨s, c, _, hc⟩ := Seminorm.bound_of_continuous hp
    (q.comp L.toLinearMap) (hq.comp L.continuous)
  let d := s.sup (fun i => max i.1 i.2)
  refine ⟨d, (c : ℝ), c.coe_nonneg, ?_⟩
  intro f B hB hf k hk n hn
  have hs : s.sup p f ≤ B := by
    refine Seminorm.finset_sup_apply_le hB ?_
    intro i hi
    have hl : max i.1 i.2 ≤ d := Finset.le_sup (f := fun i => max i.1 i.2) hi
    exact hf _ (le_trans (le_max_left _ _) hl) _ (le_trans (le_max_right _ _) hl)
  have hl : p (k,n) ≤ q := Finset.le_sup (f := p) (Finset.mem_Iic.mpr ⟨hk, hn⟩)
  refine (Seminorm.le_def.mp hl (L f)).trans ((Seminorm.le_def.mp hc f).trans ?_)
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hs c.coe_nonneg

/-- Coordinate cancellation kills the transform on the coordinate
hyperplane. The other coordinates may have arbitrary frequencies. -/
theorem piForward_zero [DecidableEq V] (f : 𝓢(V → ℝ, ℂ)) (i : V)
    (hc : ∀ v : V → ℝ, (∫ s : ℝ, f (Function.update v i s)) = 0)
    (ξ : V → ℝ) (hξ : ξ i = 0) : piForward f ξ = 0 := by
  let A (x : V → ℝ) :=
    Complex.exp (Complex.ofReal (-2 * π * ∑ j, ξ j * x j) * Complex.I)
  have hm : Green.Good A := by
    refine ⟨?_, 1, fun x => ?_⟩
    · unfold A
      fun_prop
    · simp [A, Complex.norm_exp]
  have hf : Green.Free i A := by
    intro x s
    have he : (∑ j, ξ j * (x + s • Green.dir i) j) = ∑ j, ξ j * x j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [hξ]
      · simp [Green.dir, Pi.single_eq_of_ne hj]
    unfold A
    rw [he]
  rw [piForward_apply, piFourier, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp V).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine Eq.trans ?_ (Green.cancel hm hf f hc)
  apply integral_congr_ae
  filter_upwards with x
  simp only [A, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]

end Entangled.Transfer
