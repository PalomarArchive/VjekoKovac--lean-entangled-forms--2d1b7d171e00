module

public import Entangled.PlaneRareCalc

/-!
# Evaluating measure derivatives from line and plane restrictions

All restrictions are local and can use a neighbourhood depending on
the base matrix. When two different measures vary, the direction of
one is kept constant as the other is changed.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {E : X → ℝ} {a b : ℝ}

/-- The inner derivative is in direction u, the outer one in direction v. -/
theorem hessian_plane (he : ContDiffAt ℝ 2 E x) (u v : X) (D : ℝ → ℝ)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ => E (x + s • v + t • u)) (D s) 0)
    (hd : HasDerivAt D b 0) :
    fderiv ℝ (fderiv ℝ E) x v u = b := by
  let f (s : ℝ) := x + s • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₀ : f 0 = x := by simp [f]
  have hE := (he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := (hE.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf h₀.symm).clm_apply
    (hasDerivAt_const (0:ℝ) u)
  simp only [Function.comp_apply, map_zero, add_zero] at h₂
  apply h₂.unique
  refine hd.congr_of_eventuallyEq ?_
  have ht := hf.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually (he.eventually (by norm_num)), h] with s hE' hs
  have hu : HasDerivAt (fun t : ℝ => f s + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (f s)
  exact ((hE'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu
    (by simp)).unique hs

theorem hessian_line (he : ContDiffAt ℝ 2 E x) (u : X) (D : ℝ → ℝ)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ => E (x + t • u)) (D s) s)
    (hd : HasDerivAt D b 0) :
    fderiv ℝ E x u = D 0 ∧ fderiv ℝ (fderiv ℝ E) x u u = b := by
  have hu : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  refine ⟨((he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu
    (by simp)).unique h.self_of_nhds, hessian_plane he u u D ?_ hd⟩
  filter_upwards [h] with s hs
  have hg : HasDerivAt (fun t : ℝ => s + t) 1 0 :=
    (hasDerivAt_id' (0:ℝ)).const_add s
  simpa only [Function.comp_def, add_smul, add_assoc, mul_one] using
    hs.comp_of_eq 0 hg (add_zero _).symm

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype I] in
theorem gram_line (F : Matrix I J ℝ) (z : J → ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ),
    weightedColumns F (s • z) * (weightedColumns F (s • z))ᵀ =
      F * Fᵀ + s • corr F z := by
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, 0 ≤ 1 + (s • z) j := by
    apply eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun s : ℝ => 1 + (s • z) j) 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (continuousAt_const.eventually_lt hc (show 0 < 1 + ((0:ℝ) • z) j by simp)).mono
      (fun _ hs => hs.le)
  filter_upwards [hp] with s hs
  rw [← sub_eq_iff_eq_add', weighted_gram F hs, corr, diagonal_smul,
    Matrix.mul_smul, Matrix.smul_mul]

end Entangled.Spectral.PlaneRare

namespace Entangled.ContinuousGrid.Reference
open Spectral Matrix Filter
open scoped Topology

variable {V D J K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype J] [Fintype K] (R : Reference V D)
    {t l : ℝ} {p : V → ℝ} {r : V}
    {S : (V → D → ℝ) → Matrix D J ℝ} {C : (V → D → ℝ) → Matrix D K ℝ}
    {z : V → J → ℝ} {w : V → K → ℝ}

theorem rare_smooth (hs : R.TraceBlock t p r S z) (hc : R.TraceBlock t p r C w)
    (hl : small l (S (R.mass t p))) :
    ContDiffAt ℝ 2 (fun X => rarePotential l (S X) (C X)) (R.mass t p) :=
  PlaneRare.smooth hs.smooth hc.smooth (PlaneRare.unit_of_small hl)

omit [DecidableEq D] in
theorem line_Q {E : (V → D → ℝ) → ℝ} (he : ContDiffAt ℝ 2 E (R.mass t p))
    (i : V) (D' : ℝ → ℝ) {b : ℝ}
    (h : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun u : ℝ =>
      E (R.mass t p + u • (t • R.first t p i))) (D' s) s)
    (hd : HasDerivAt D' b 0) :
    R.A E t p i = D' 0 ∧ R.Q E t p i i = b := by
  simpa only [A, Q, map_smul, _root_.smul_apply, smul_eq_mul, sq, mul_assoc] using
    (PlaneRare.hessian_line he _ D' h hd)

omit [DecidableEq D] in
theorem plane_Q {E : (V → D → ℝ) → ℝ} (he : ContDiffAt ℝ 2 E (R.mass t p))
    (i j : V) (D' : ℝ → ℝ) {b : ℝ}
    (h : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun u : ℝ =>
      E (R.mass t p + s • (t • R.first t p j) + u • (t • R.first t p i))) (D' s) 0)
    (hd : HasDerivAt D' b 0) :
    R.Q E t p i j = b := by
  simpa only [Q, map_smul, _root_.smul_apply, smul_eq_mul, sq, mul_assoc] using
    (PlaneRare.hessian_plane he _ _ D' h hd)


omit [Fintype J] in
theorem TraceBlock.row_eq {R : Reference V D} (h : R.TraceBlock t p r S z) (s : ℝ) :
    S (R.mass t p + s • (t • R.first t p r)) = weightedRows (S (R.mass t p)) (s • R.Z t p r) := by
  ext i j
  rw [weightedRows_entry]
  exact h.row s i j

omit [DecidableEq D] in
theorem TraceBlock.col_eq [DecidableEq J] {R : Reference V D} (h : R.TraceBlock t p r S z)
    (i : V) (hi : i ≠ r) (s : ℝ) :
    S (R.mass t p + s • (t • R.first t p i)) = weightedColumns (S (R.mass t p)) (s • z i) := by
  ext x y
  rw [weightedColumns, mul_diagonal]
  exact h.col i hi s x y

end Entangled.ContinuousGrid.Reference
