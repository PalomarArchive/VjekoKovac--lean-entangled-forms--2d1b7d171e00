module

public import Entangled.MoveEdgeStar
public import Entangled.MoveTrace

/-!
# Absolute integrability of the trace–log endpoints

The Hilbert–Schmidt estimate was formulated using nonnegative integrals.
Here the matrix entries are measurable functions of the centre and the
trace potential is continuous in these entries. Thus the endpoint
estimates also give genuine Lebesgue integrals of the real potentials.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Set Finset
open scoped ENNReal

variable {V E I J : Type} {δ : ℝ}

theorem Spectral.measurable_potential_of_entries [Fintype I] [Fintype J] [DecidableEq I]
    {X : Type} [MeasurableSpace X] (hd : 0 < δ) (F : X → Matrix I J ℝ)
    (hF : ∀ i j, Measurable (fun z => F z i j)) :
    Measurable (fun z => Spectral.potential δ (F z)) := by
  let f (A : I → J → ℝ) := Spectral.potential δ (Matrix.of A)
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun A => ?_
    refine (Spectral.potential_hasFDerivAt hd
      (F := fun B : I → J → ℝ => Matrix.of B) (x := A) ?_).continuousAt
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  have hm : Measurable (fun z i j => F z i j) :=
    Measurable.of_eval fun i => Measurable.of_eval (hF i)
  exact hc.measurable.comp hm

namespace ContinuousGrid.WindowData

variable [Fintype E] {G : Graph V E} {r : V} {n m : ℕ} {t : ℝ}
    {L : Forms V} {P : Set V} (D : WindowData G P L n m)
    [Fintype I] [DecidableEq I] (A : IncidentBlock G r I)

omit [DecidableEq I] in
theorem star_measurable (ht : 0 < t) (y α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (x : Fin (m+2)) (b : I → Fin (m+2)) :
    Measurable (fun z => A.op (coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit)
      α D.K x b) := by
  let W z := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
  obtain ⟨_,hμ,hk⟩ := D.edge_components_measurable ht y α hα
  have h (j : I) : Measurable (fun z => A.kernel (W z) D.K j x (b j)) := by
    unfold IncidentBlock.kernel
    by_cases hj : G.left (A.edge j) = r
    · simp only [ite_eq_left hj]
      exact hk _ _ _
    · simp only [ite_eq_right hj, Function.swap]
      exact hk _ _ _
  simp only [IncidentBlock.op, Spectral.massBlock, Matrix.of_apply]
  refine ((hμ r x).sqrt.mul (Finset.measurable_fun_prod _ fun j _ => h j)).mul ?_
  exact Finset.measurable_fun_prod _ fun j _ => (hμ (A.other j) (b j)).sqrt

private theorem abs_integral_bound (w F : Plane → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hm : Measurable w) (hf : Measurable F) {B : ℝ≥0∞} (hb : B < ∞)
    (h : (∫⁻ z, ENNReal.ofReal (w z * |F z|)) ≤ B) :
    Integrable (fun z => w z * F z) ∧ (∫ z, |w z * F z|) ≤ B.toReal := by
  have hμ := (hm.mul hf).aestronglyMeasurable (μ := volume)
  constructor
  · refine ⟨hμ, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)]
    exact h.trans_lt hb
  · have hmf : AEStronglyMeasurable (fun z => |w z * F z|) volume := by
      simpa only [Real.norm_eq_abs, Pi.mul_apply] using hμ.norm
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => abs_nonneg _)
      hmf]
    simp only [abs_mul, abs_of_nonneg (hw _)]
    exact ENNReal.toReal_mono hb.ne h

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i) (hn : 0 < n)
    (hS : ∀ i x, x ∉ S i → D.U i x = 0) (hL : Transverse G L)
    (ht : 0 < t) (y α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)

include hτ hm hn hS hL hα hd hd'

theorem star_integral (i : I) :
    let W z := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
    let F z := (W z).mass * Spectral.potential δ (A.op (W z) α D.K)
    Integrable F ∧ (∫ z, |F z|) ≤
      (ENNReal.ofReal (starLog G δ) *
        (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))).toReal := by
  intro W F
  have hb := allEdgeBudget_finite G L
  exact abs_integral_bound (fun z => (W z).mass)
    (fun z => Spectral.potential δ (A.op (W z) α D.K)) (fun z => (W z).mass_pos.le)
    (D.edge_components_measurable ht y α hα).1
    (Spectral.measurable_potential_of_entries hd _ (D.star_measurable A ht y α hα))
    (by finiteness) (D.star_endpoint S hτ hm hn hS hL ht y α hα hd hd' A i)

theorem join_integral [Fintype J] [DecidableEq J] (C : IncidentBlock G r J) (i : I) (j : J) :
    let W z := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
    let F z := (W z).mass *
      Spectral.potential δ ((A.op (W z) α D.K).fromCols (C.op (W z) α D.K))
    Integrable F ∧ (∫ z, |F z|) ≤
      (ENNReal.ofReal (starLog G δ) *
        (2 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))))).toReal := by
  intro W F
  have hb := allEdgeBudget_finite G L
  refine abs_integral_bound (fun z => (W z).mass)
    (fun z => Spectral.potential δ ((A.op (W z) α D.K).fromCols (C.op (W z) α D.K)))
    (fun z => (W z).mass_pos.le) (D.edge_components_measurable ht y α hα).1
    (Spectral.measurable_potential_of_entries hd _ ?_)
    (by finiteness) (D.join_endpoint S hτ hm hn hS hL ht y α hα hd hd' A C i j)
  rintro x (b|b)
  · exact D.star_measurable A ht y α hα x b
  · exact D.star_measurable C ht y α hα x b

end ContinuousGrid.WindowData
end Entangled
