module

public import Entangled.GraphBudget
public import Entangled.GraphInc
public import Entangled.GraphSix
public import Entangled.GraphReorder

/-!
# Summing the triangle terms on a Gaussian window

In the two incident cases K times the starting scale is the same B
as in the exterior case. This removes every power of the cutoff.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Atom.Triangle Finset Spectral Matrix
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {β a b δ : ℝ}

/-- The test at the auxiliary parameter in the complementary projection. -/
theorem inside_last (he : touch G r D.e) (hrt : r ≠ t) (hst : s ≠ t)
    (u : Parameter V) (δ : ℝ) :
    let d := (D.graph u).inside he s t
    d.sc.cost δ d.Zᵀ d.Jᵀ =
      Arms.cost G (D.graph u).μ (D.graph u).σ (D.graph u).normal t r s r δ := by
  let d := D.graph u
  exact Arms.model_last (d.normal_control r s t) (d.inside_marginals r s t)
    (d.normal_weight he s t) hrt hst δ

theorem inside_six (he : touch G r D.e) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (u : Parameter V) (δ : ℝ) :
    ((D.graph u).inside he s t).stars δ =
      Arms.six G (D.graph u).μ (D.graph u).σ (D.graph u).normal r s t r (cap V (4^8)) δ := by
  let d := D.graph u
  exact Arms.model_six (d.normal_control r s t) (d.inside_marginals r s t)
    (d.normal_weight he s t) hrs hrt hst δ

theorem exterior_six (he : Apart G D.e r s t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (u : Parameter V) (δ : ℝ) :
    ((D.graph u).exterior he).stars δ =
      Arms.six G (D.graph u).μ (D.graph u).σ (D.graph u).F r s t (G.right D.e) (cap V (4^8)) δ := by
  let d := D.graph u
  exact Arms.model_six (d.exterior_control he) (d.exterior_marginals he)
    (d.exterior_weight he) hrs hrt hst δ

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm
theorem sum_exterior (he : Apart G D.e r s t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, Majorant (D.law a b β) (fun u =>
      Arms.six G (D.graph u).μ (D.graph u).σ (D.graph u).F r s t (G.right D.e)
        (cap V (4^8)) (D.bandScale j))
      (bandCoeff V C * (1+β)^4 * areas n m S D.e * (D.H + j)^4)) :
    (∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β) ≤
      ENNReal.ofReal (shortCoeff V C * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  have hc' := bandCoeff_nonneg V hc
  have hp := D.area_ge_zero S
  simp_rw [← fun u => (D.graph u).exterior_eq he hrs hrt hst]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (D.short_loss S hτ hm hc β))
  refine Modes.short_majorized _ (fun u => (D.graph u).exterior he) (by norm_num)
    (cap_pos V).le (by positivity) (D.H_ge_one S hτ) 4 D.bandScale
    (fun j => (D.bandScale_bounds j).1) D.exterior_band ?_
  intro j
  simp_rw [D.exterior_six he hrs hrt hst]
  exact h j

theorem sum_incident (he : touch G r D.e) (ho : ¬ touch G s D.e)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    {C A : ℝ} (hc : 0 ≤ C) (hA : 0 ≤ A)
    (high : Majorant (D.law a b β) (fun u =>
      ((D.graph u).incidence he ho hrt).budget (D.bandScale 0))
      (A * (1+β)^4 * restrictedCost 5 (areas n m S)))
    (low : ∀ j, Majorant (D.law a b β) (fun u =>
      Arms.six G (D.graph u).μ (D.graph u).σ (D.graph u).normal r s t r
        (cap V (4^8)) (D.bandScale j))
      (bandCoeff V C * (1+β)^4 * areas n m S D.e * (D.H + j)^4)) :
    (∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β) ≤
      ENNReal.ofReal ((A + shortCoeff V C) * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  have hc' := bandCoeff_nonneg V hc
  have hp := D.area_ge_zero S
  have hk := D.K_one
  have hc₅ := D.fifth_nonneg S hτ hm
  have hsh := shortCoeff_nonneg V hc
  have heq : D.K * (4^8 / D.K) ≤ 4^8 := le_of_eq (mul_div_cancel₀ _ (by positivity))
  simp_rw [← fun u => (D.graph u).incidence_eq he ho hrs hrt hst]
  rw [add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (D.short_loss S hτ hm hc β)))
  refine Modes.incident_majorized _ (fun u => (D.graph u).inside he s t)
    (fun u => (D.graph u).incidence he ho hrt) (D.bandScale_bounds 0).1 hk
    (cap_pos V).le (by positivity) D.high_band heq (by positivity) (D.H_ge_one S hτ)
    high 4 D.bandScale (fun j => (D.bandScale_bounds j).1) (fun j => (D.bandScale_bounds j).2.2) ?_
  intro j
  simp_rw [D.inside_six he hrs hrt hst]
  exact low j

end Entangled.ContinuousGrid.WindowData
