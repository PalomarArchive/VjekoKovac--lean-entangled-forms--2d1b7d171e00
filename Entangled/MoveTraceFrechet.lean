module

public import Entangled.MoveTrace

/-!
# Fréchet chain rule for the regularized trace in §4.3

The increments of the matrix logarithm are linear combinations of the
increments of the Gram entries with continuous coefficients. These
coefficients are integrals of products of two resolvents. This yields
Fréchet differentiability even at a rank change. Applying the supporting
plane inequalities then identifies the first Fréchet derivative of Φ.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Filter
open scoped Topology

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem logMatrix_contDiffAt {δ : ℝ} (hd : 0 < δ) {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => (F y * (F y)ᵀ) i j) x) (i j : I) :
    ContDiffAt ℝ 1 (fun y => logMatrix δ (F y) i j) x := by
  let U := {y | ∀ k l, ContDiffAt ℝ 1 (fun z => (F z * (F z)ᵀ) k l) y}
  have hu : U ∈ 𝓝 x :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => (hg k l).eventually (by norm_num)
  refine contDiffAt_one_iff.mpr ⟨fun y =>
    ∑ l, ∑ k, logCoeff δ (F y) (F y) i j k l • fderiv ℝ (fun z => (F z * (F z)ᵀ) k l) y,
    U, hu, ?_, ?_⟩
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    have hc (k l : I) := (hy k l).continuousAt
    exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun k _ =>
      (logCoeff_continuousAt hd hc hc i j k l).tendsto.smul
        ((hy k l).fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto
  · intro y hy
    exact logMatrix_hasFDerivAt (F := F) hd
      (fun k l => (hy k l).differentiableAt (by norm_num)) i j

/-- Twice continuous Fréchet differentiability of the trace potential.
Only the entries of the Gram matrix need to be twice continuously differentiable. -/
theorem potential_contDiffAt {δ : ℝ} (hd : 0 < δ) {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => (F y * (F y)ᵀ) i j) x) :
    ContDiffAt ℝ 2 (fun y => potential δ (F y)) x := by
  let U := {y | ∀ i j, ContDiffAt ℝ 2 (fun z => (F z * (F z)ᵀ) i j) y}
  have hu : U ∈ 𝓝 x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hg i j).eventually (by norm_num)
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨fun y =>
    ∑ i, ∑ j, logMatrix δ (F y) i j • fderiv ℝ (fun z => (F z * (F z)ᵀ) i j) y,
    ⟨U, hu, ?_⟩, ?_⟩
  · intro y hy
    exact potential_hasFDerivAt (F := F) hd
      (fun i j => (hy i j).differentiableAt (by norm_num))
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (logMatrix_contDiffAt (F := F) hd
        (fun k l => (hg k l).of_le (by norm_num)) i j).fun_smul
        ((hg i j).fderiv_right (m := 1) (by norm_num))

theorem potential_eventually_differentiableAt {δ : ℝ} (hd : 0 < δ)
    {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => (F y * (F y)ᵀ) i j) x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => potential δ (F z)) y := by
  filter_upwards [(potential_contDiffAt hd hg).eventually (by norm_num)] with y hy
  exact hy.differentiableAt (by norm_num)

theorem potential_fderiv_differentiableAt {δ : ℝ} (hd : 0 < δ)
    {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => (F y * (F y)ᵀ) i j) x) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => potential δ (F y))) x := by
  exact ((potential_contDiffAt hd hg).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

/-- The full mixed second derivative. The first term is the polarized
Gram Hessian and the second is the log pairing with the mixed Gram variation. -/
theorem potential_fderiv_fderiv {δ : ℝ} (hd : 0 < δ)
    {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => (F y * (F y)ᵀ) i j) x) (u v : X) :
    fderiv ℝ (fderiv ℝ (fun y => potential δ (F y))) x u v =
      polarization δ (F x)
        (Matrix.of fun i j => fderiv ℝ (fun y => (F y * (F y)ᵀ) i j) x u)
        (Matrix.of fun i j => fderiv ℝ (fun y => (F y * (F y)ᵀ) i j) x v) +
      logPair δ (F x)
        (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (fun y => (F y * (F y)ᵀ) i j)) x u v) := by
  let a (s : ℝ) := x + s • u
  have ha : HasDerivAt a u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have ha₀ : a 0 = x := by simp [a]
  let g (i j : I) := fun y => (F y * (F y)ᵀ) i j
  let D (y w : X) := Matrix.of fun i j => fderiv ℝ (g i j) y w
  let W := Matrix.of fun i j => fderiv ℝ (fderiv ℝ (g i j)) x u v
  have h₁ (i j : I) : HasDerivAt (fun s => g i j (a s)) (D x u i j) 0 :=
    ((hg i j).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha ha₀.symm
  have h₂ (i j : I) : HasDerivAt (fun s => D (a s) v i j) (W i j) 0 := by
    have H := ((hg i j).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa only [Function.comp_apply, map_zero, add_zero, D, W, g, Matrix.of_apply] using
      (H.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha ha₀.symm).clm_apply (hasDerivAt_const (0:ℝ) v)
  have hd₁ := logPair_hasDerivAt (F := fun s => F (a s)) (V := fun s => D (a s) v)
    (D := D x u) (W := W) hd h₁ h₂
  rw [ha₀] at hd₁
  have hd₂ := ((potential_fderiv_differentiableAt hd hg).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ha ha₀.symm).clm_apply (hasDerivAt_const (0 : ℝ) v)
  simp only [Function.comp_apply, map_zero, add_zero] at hd₂
  apply hd₂.unique
  refine hd₁.congr_of_eventuallyEq ?_
  have he : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (g i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hg i j).eventually (by norm_num)
  have ht := ha.continuousAt.tendsto
  rw [ha₀] at ht
  filter_upwards [ht.eventually he] with s hs
  exact potential_fderiv (F := F) hd (fun i j => (hs i j).differentiableAt (by norm_num)) v

end Entangled.Spectral
