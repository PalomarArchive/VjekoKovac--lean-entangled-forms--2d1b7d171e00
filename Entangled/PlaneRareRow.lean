module

public import Entangled.PlaneRareDual

/-!
# The exceptional row in §6.2

The measure at the row is shared, so the normalized matrices of both
blocks acquire the same left multiplier. This proves the claimed lower
bound for the actual Fréchet Hessian in the scaled centre direction.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] {l : ℝ} {S : Matrix I J ℝ}

theorem dual_affine (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    (d : I → ℝ) (s : ℝ) (hd : ∀ i, 0 ≤ 1 + (s • d) i)
    (hu : IsUnit ((1 - l • (Sᵀ * S)) - s • (l • (Sᵀ * diagonal d * S)))) :
    rarePotential l (weightedRows S (s • d)) (weightedRows C (s • d)) =
      dualValue ((1 - l • (Sᵀ * S)) - s • (l • (Sᵀ * diagonal d * S)))
        (Sᵀ * C + s • (Sᵀ * diagonal d * C)) := by
  have ha : 1 - l • ((weightedRows S (s • d))ᵀ * weightedRows S (s • d)) =
      (1 - l • (Sᵀ * S)) - s • (l • (Sᵀ * diagonal d * S)) := by
    rw [weighted_product S S hd, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_comm l s, sub_add_eq_sub_sub]
  rw [dual_value _ (ha.symm ▸ hu), ha, weighted_product S C hd, diagonal_smul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem row_curve (hs : small l S) (C : Matrix I K ℝ) (d : I → ℝ) :
    let A := 1 - l • (Sᵀ * S)
    let B := Sᵀ * C
    let D := Sᵀ * diagonal d * C
    let U := l • (Sᵀ * diagonal d * S)
    ∃ f : ℝ → ℝ, f 0 = rareLinear l S C d ∧
      (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ =>
        rarePotential l (weightedRows S (t • d)) (weightedRows C (t • d))) (f s) s) ∧
      HasDerivAt f (dualPure A B D U) 0 := by
  intro A B D U
  have ha : Aᵀ = A := by simp [A]
  have hu : Uᵀ = U := by simp [U, Matrix.mul_assoc]
  obtain ⟨h,h'⟩ := dual_curve A U B D (dual_unit hs) ha hu
  refine ⟨_, ?_, ?_, h'⟩
  · simp only [zero_smul, sub_zero, add_zero, dualFirst, A, B,
      dual_opt C (dual_unit hs), rareLinear, U, D, Matrix.smul_mul, hsDot_smul']
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, 0 ≤ 1 + (s • d) i := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun s : ℝ => 1 + (s • d) i) 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (continuousAt_const.eventually_lt hc (show 0 < 1 + ((0:ℝ) • d) i by simp)).mono
      (fun _ hs => hs.le)
  filter_upwards [(hp.and h).eventually_nhds] with s hnear
  exact hnear.self_of_nhds.2.2.congr_of_eventuallyEq
    (hnear.mono fun t ht => dual_affine l S C d t ht.1 ht.2.1)

end Entangled.Spectral.PlaneRare

namespace Entangled.ContinuousGrid.Reference
open Spectral Spectral.PlaneRare Matrix Filter
open scoped Topology

variable {V D J K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype K] (R : Reference V D)
    {t l b : ℝ} {p : V → ℝ} {r : V}
    {S : (V → D → ℝ) → Matrix D J ℝ} {C : (V → D → ℝ) → Matrix D K ℝ}
    {z : V → J → ℝ} {w : V → K → ℝ}

theorem A_Q_rare_row (hs : R.TraceBlock t p r S z) (hc : R.TraceBlock t p r C w)
    (hl : small l (S (R.mass t p))) :
    let M := R.mass t p
    let d := R.Z t p r
    let E := fun X => rarePotential l (S X) (C X)
    R.A E t p r = rareLinear l (S M) (C M) d ∧
    R.Q E t p r r = dualPure (1 - l • ((S M)ᵀ * S M)) ((S M)ᵀ * C M)
      ((S M)ᵀ * diagonal d * C M) (l • ((S M)ᵀ * diagonal d * S M)) := by
  intro M d E
  obtain ⟨f,h₀,h,h'⟩ := row_curve hl (C M) d
  rw [← h₀]
  apply R.line_Q (R.rare_smooth hs hc hl) r f _ h'
  simp_rw [hs.row_eq, hc.row_eq]
  exact h

theorem Q_rare_row (hs : R.TraceBlock t p r S z) (hc : R.TraceBlock t p r C w)
    (hl : 0 ≤ l) (hb : l*b ≤ 1/4) (hop : opSq (S (R.mass t p))ᵀ b) :
    let M := R.mass t p
    2 * energy ((S M)ᵀ * diagonal (R.Z t p r) * res l (S M) * C M) ≤
      R.Q (fun X => rarePotential l (S X) (C X)) t p r r := by
  intro M
  rw [(R.A_Q_rare_row hs hc (small_of_op hop hl hb)).2]
  exact dual_lower hl hb hop _ _

end Entangled.ContinuousGrid.Reference
