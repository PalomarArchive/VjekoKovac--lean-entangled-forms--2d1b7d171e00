module

public import Entangled.PlaneRareLine

/-!
# Column diagonals of the exceptional potential

Changing the distinguished column produces two resolvent insertions.
Every other column enters the other Gram matrix affinely. These formulas
translate the algebraic coefficients in MixedRareHessian to Fréchet
derivatives of the Gaussian mass functional.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter MoveDual
open scoped Matrix.Norms.Operator Topology

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    {l : ℝ} {S : Matrix I J ℝ}

def gramAt (S : Matrix I J ℝ) (U : Matrix I I ℝ) (s : ℝ) :=
  S * Sᵀ + s • U

omit [DecidableEq I] in
theorem gramAt_deriv (S : Matrix I J ℝ) (U : Matrix I I ℝ) (s : ℝ) :
    HasDerivAt (gramAt S U) U s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const U).const_add (S * Sᵀ)

theorem gramAt_unit (hs : small l S) (U : Matrix I I ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), IsUnit (1 - l • gramAt S U s) := by
  have hh : IsUnit (1 - l • gramAt S U 0) := by
    simpa [gramAt] using unit_of_small hs
  exact (((gramAt_deriv S U 0).const_smul l).const_sub 1).continuousAt
    (Units.isOpen.mem_nhds hh)

omit [DecidableEq I] in
theorem dot_right {f : ℝ → Matrix I I ℝ} {U : Matrix I I ℝ} {t : ℝ}
    (Y : Matrix I I ℝ) (hf : HasDerivAt f U t) :
    HasDerivAt (fun s => hsDot Y (f s)) (hsDot Y U) t := by
  simpa only [hsDot_comm _ Y] using dot_fixed hf Y

def distinguishedFirst (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    (U : Matrix I I ℝ) (s : ℝ) :=
  hsDot (C * Cᵀ) (R l (gramAt S U s) * U * R l (gramAt S U s))

theorem distinguished_curve [DecidableEq J] (hs : small l S) (C : Matrix I K ℝ) (d : J → ℝ) :
    let U := corr S d
    (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ =>
      rarePotential l (weightedColumns S (t • d)) C) (distinguishedFirst l S C U s) s) ∧
    HasDerivAt (distinguishedFirst l S C U) (rarePure l S C U) 0 := by
  intro U
  have h₀ : IsUnit (1 - l • gramAt S U 0) := (gramAt_unit hs U).self_of_nhds
  constructor
  · filter_upwards [((gramAt_unit hs U).and (gram_line S d)).eventually_nhds] with s h
    refine (dot_right (C * Cᵀ) (P_deriv (gramAt_deriv S U s)
      h.self_of_nhds.1)).congr_of_eventuallyEq ?_
    filter_upwards [h] with t ht
    have hu := ht.1
    have he : weightedColumns S (t • d) * (weightedColumns S (t • d))ᵀ = gramAt S U t := ht.2
    rw [← he] at hu
    rw [rarePotential, ← he, P_gram hu]
  · have hh := dot_right (C * Cᵀ) (sandwich_deriv (gramAt_deriv S U 0) h₀)
    rw [hsDot_smul', show gramAt S U 0 = S * Sᵀ by simp [gramAt],
      R_gram (unit_of_small hs)] at hh
    exact hh

end Entangled.Spectral.PlaneRare

namespace Entangled.ContinuousGrid.Reference
open Spectral Spectral.PlaneRare Matrix Filter
open scoped Topology

variable {V D J K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] (R : Reference V D)
    {t l b : ℝ} {p : V → ℝ} {r : V}
    {S : (V → D → ℝ) → Matrix D J ℝ} {C : (V → D → ℝ) → Matrix D K ℝ}
    {z : V → J → ℝ} {w : V → K → ℝ}

theorem A_Q_rare_exceptional (hs : R.TraceBlock t p r S z) (hc : R.TraceBlock t p r C w)
    (hl : small l (S (R.mass t p))) (i : V) (hi : i ≠ r) (hw : w i = 0) :
    let M := R.mass t p
    let U := corr (S M) (z i)
    let E := fun X => rarePotential l (S X) (C X)
    R.A E t p i = hsDot (C M * (C M)ᵀ) (res l (S M) * U * res l (S M)) ∧
    R.Q E t p i i = rarePure l (S M) (C M) U := by
  intro M U E
  obtain ⟨h,h'⟩ := distinguished_curve hl (C M) (z i)
  have he : distinguishedFirst l (S M) (C M) U 0 =
      hsDot (C M * (C M)ᵀ) (res l (S M) * U * res l (S M)) := by
    rw [distinguishedFirst, show gramAt (S M) U 0 = S M * (S M)ᵀ by simp [gramAt],
      R_gram (unit_of_small hl)]
  rw [← he]
  refine R.line_Q (R.rare_smooth hs hc hl) i _ ?_ h'
  have hz (s : ℝ) : weightedColumns (C (R.mass t p)) (s • w i) = C (R.mass t p) := by
    simp [weightedColumns, hw]
  simp_rw [hs.col_eq i hi, hc.col_eq i hi, hz]
  exact h

theorem A_Q_rare_ordinary (hs : R.TraceBlock t p r S z) (hc : R.TraceBlock t p r C w)
    (hl : small l (S (R.mass t p))) (i : V) (hi : i ≠ r) (hz : z i = 0) :
    let M := R.mass t p
    let E := fun X => rarePotential l (S X) (C X)
    R.A E t p i = hsDot (corr (C M) (w i)) (resProduct l (S M)) ∧
    R.Q E t p i i = 0 := by
  intro M E
  let c := hsDot (corr (C M) (w i)) (resProduct l (S M))
  refine R.line_Q (R.rare_smooth hs hc hl) i (fun _ => c) ?_ (hasDerivAt_const _ _)
  filter_upwards [(gram_line (C M) (w i)).eventually_nhds] with s h
  have hd : HasDerivAt (fun a : ℝ => rarePotential l (S M) (C M) + a * c) c s := by
    simpa using ((hasDerivAt_id' s).mul_const c).const_add (rarePotential l (S M) (C M))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h] with a ha
  rw [hs.col_eq i hi, hc.col_eq i hi, hz, smul_zero, rarePotential,
    show weightedColumns (S M) 0 = S M by simp [weightedColumns], ha,
    hsDot_add, hsDot_smul]
  rfl

end Entangled.ContinuousGrid.Reference
