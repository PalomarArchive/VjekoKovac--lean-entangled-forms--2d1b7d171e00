module

public import Entangled.MoveTraceFrechet
public import Entangled.MoveLogVariation
public import Entangled.MixedRow
public import Entangled.ShiftChain

/-!
# Linking the trace variations to the Gaussian centre calculation

Only the values on the line through the current mass array in the
chosen direction are needed to identify the variations. In particular
the direction may vanish on arbitrary cells. The direction is scaled
by t before taking either derivative, as in §4.3.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Filter
open scoped Topology

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {δ : ℝ}

theorem potential_weightedRows (δ : ℝ) (F : Matrix I J ℝ) (z : I → ℝ) :
    potential δ (weightedRows F z) = potential δ (weightedColumns Fᵀ z) := by
  rw [weightedRows, potential_transpose]

/-- First and second Fréchet derivatives evaluated on a line of measure variations. -/
theorem potential_line_fderiv (hd : 0 < δ) {E : X → ℝ} {x u : X}
    (hE : ContDiffAt ℝ 2 E x) (F : Matrix I J ℝ) (z : J → ℝ)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), E (x + s • u) = potential δ (weightedColumns F (s • z))) :
    fderiv ℝ E x u = logPair δ F (corr F z) ∧
      fderiv ℝ (fderiv ℝ E) x u u = gramHessian δ F (corr F z) := by
  let a (s : ℝ) := x + s • u
  have ha (s : ℝ) : HasDerivAt a u s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const u).const_add x
  have ha₀ : a 0 = x := by simp [a]
  have h₁ := (hE.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (ha 0) ha₀.symm
  refine ⟨h₁.unique ((potential_measure_first hd F z).congr_of_eventuallyEq he), ?_⟩
  have hD := (hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := (hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha 0) ha₀.symm).clm_apply
    (hasDerivAt_const (0:ℝ) u)
  simp only [Function.comp_apply, map_zero, add_zero] at h₂
  apply h₂.unique
  refine (potential_measure_second hd F z).congr_of_eventuallyEq ?_
  have ht := (ha 0).continuousAt.tendsto
  rw [ha₀] at ht
  filter_upwards [ht.eventually (hE.eventually (by norm_num)), he.eventually_nhds] with s hs he'
  have hu := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (ha s)
  exact (hu.congr_of_eventuallyEq (EventuallyEq.symm he')).deriv.symm

theorem potential_row_line_fderiv (hd : 0 < δ) {E : X → ℝ} {x u : X}
    (hE : ContDiffAt ℝ 2 E x) (F : Matrix I J ℝ) (z : I → ℝ)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), E (x + s • u) = potential δ (weightedRows F (s • z))) :
    fderiv ℝ E x u = logPair δ Fᵀ (corr Fᵀ z) ∧
      fderiv ℝ (fderiv ℝ E) x u u = gramHessian δ Fᵀ (corr Fᵀ z) :=
  potential_line_fderiv hd hE Fᵀ z (he.mono fun _ h => h.trans (potential_weightedRows _ _ _))

end Entangled.Spectral

namespace Entangled.ContinuousGrid.Reference
open Entangled.Spectral Matrix Filter
open scoped Topology

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (R : Reference V D) {E : (V → D → ℝ) → ℝ} {t δ : ℝ} {p : V → ℝ} {i : V}

/-- Column insertion, with the multiplier zero on blocks missing the vertex. -/
theorem A_Q_potential_column (hd : 0 < δ) (hE : ContDiffAt ℝ 2 E (R.mass t p))
    (F : Matrix I J ℝ) (z : J → ℝ)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), E (R.mass t p + s • (t • R.first t p i)) =
      potential δ (weightedColumns F (s • z))) :
    R.A E t p i = logPair δ F (corr F z) ∧
      R.Q E t p i i = gramHessian δ F (corr F z) := by
  simpa only [A, Q, map_smul, _root_.smul_apply, smul_eq_mul, sq, mul_assoc] using
    (potential_line_fderiv hd hE F z he)

/-- Row insertion on the entire matrix, including all concatenated blocks. -/
theorem A_Q_potential_row (hd : 0 < δ) (hE : ContDiffAt ℝ 2 E (R.mass t p))
    (F : Matrix I J ℝ) (z : I → ℝ)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), E (R.mass t p + s • (t • R.first t p i)) =
      potential δ (weightedRows F (s • z))) :
    R.A E t p i = logPair δ Fᵀ (corr Fᵀ z) ∧
      R.Q E t p i i = gramHessian δ Fᵀ (corr Fᵀ z) :=
  R.A_Q_potential_column hd hE Fᵀ z (he.mono fun _ h => h.trans (potential_weightedRows _ _ _))

end Entangled.ContinuousGrid.Reference
