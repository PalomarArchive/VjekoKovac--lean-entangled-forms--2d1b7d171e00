module

public import Entangled.PlaneRowOriginal
public import Entangled.PlaneScaleVelocity
public import Entangled.PlaneColumnLog

/-!
# Separating the row with the original law

Measurability and positivity transfer from the analytic model. The
positive density used to change variables cancels from the Hessian.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Finset Transport Column

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β A M C : ℝ} {r : V} {α : V → ℝ}
    {hα : ∀ i, α i ∈ Icc (1:ℝ) 2} {F : Functional V m}

theorem originalQ_aesm (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (h : D.Admissible r β hα F) (i j : V) :
    AEStronglyMeasurable (fun u => D.originalQ r hα F β u i j) (D.law a b β) := by
  apply AEMeasurable.aestronglyMeasurable
  unfold law
  rw [← parameterEquiv_map ha b hβ D.mass_measurable,
    (parameterEquiv V).measurableEmbedding.aemeasurable_map_iff]
  apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
  have he := (h.weightedQ_aesm ha b i j).aemeasurable
  have hm := D.mass_measurable.comp (parameterEquiv V).measurable
  have hd : Measurable (fun x : ScaledPoint V => shiftDensity β x.2.2) := (shiftDensity_measurable β).comp measurable_snd.snd
  refine ((he.mul measurable_fst.aemeasurable).div
    (hm.aemeasurable.mul hd.aemeasurable)).congr ?_
  filter_upwards [scaledBase_pos ha b] with x hx
  simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, parameterEquiv_pos hx, D.weightedQ_eq r hα F β x hx]
  have hw := (D.weights (toParameter x)).mass_pos
  have hs := shiftDensity_pos hβ x.2.2
  field_simp
  rw [parameterEquiv_pos hx, mul_div_cancel_left₀ _ hw.ne']

theorem originalQ_nonneg (h : D.Admissible r β hα F) (u : Parameter V) (i : V) :
    0 ≤ D.originalQ r hα F β u i i := by
  have ht := positiveScale_pos u.1
  let p := center L u.2.2 + u.2.1
  exact nonneg_of_mul_nonneg_right (h.nonneg _ p ht i) (D.data_pos ht p)

def mixedCoeff (G : Graph V E) (δ : ℝ) : ℝ :=
  152 * ((3 + 2 * (1 + starCoeff G + starCoeff G)^2) * Real.log (2/δ)) *
    (starCoeff G ^ Fintype.card V)^4

def logRowBound (L : Forms V) (r : V) (β M C A : ℝ) : ℝ :=
  2 * (M + Reference.velocityCost L * (1+β) * C * (univ.erase r).card *
    ((univ.erase r).card * A))

theorem absorb_log (ha : 0 < a) (hβ : 0 < β) (h : D.Admissible r β hα F)
    (hq : let T := D.model r β hα F
          Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M)
    (B : V → Parameter V → ℝ) (hb : ∀ i, Diagonal (D.law a b β) (B i) A) (hc : 0 ≤ C)
    (hm : ∀ u i j, i ≠ r → j ≠ r → i ≠ j →
      |D.originalQ r hα F β u i j| ≤ C * Real.sqrt (B i u * B j u)) :
    Diagonal (D.law a b β) (fun u => D.originalQ r hα F β u r r)
      (logRowBound L r β M C A) := by
  have hv := zero_le_one.trans (Reference.velocityCost_one L)
  exact (D.budget_law r hα F ha hβ hq).log_row B hb (D.originalQ_aesm ha b hβ h r r)
    (ae_of_all _ (D.originalQ_nonneg h))
    (ae_of_all _ fun _ i j => D.velocityBound r β hα F i j hβ.le) (by positivity)
    hc (ae_of_all _ hm)

end Entangled.ContinuousGrid.WindowData
