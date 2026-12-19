module

public import Entangled.PlaneScaleWindow
public import Entangled.PlaneColumnIntegral

/-!
# Removing the scaled shift and the density from a heat estimate

The change of variables is extended by the identity on the shift at
nonpositive scales. It is then a measurable equivalence globally.
Consequently integrability of the transported expression implies
integrability under the original window law without a separate
measurability assumption on the latter representative.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Column
open scoped ENNReal

variable {V : Type} [Fintype V] {a b β A : ℝ} {w : Parameter V → ℝ}

def parameterEquiv (V : Type) [Fintype V] : ScaledPoint V ≃ᵐ Parameter V where
  toFun x := (x.1, positiveScale x.1 • x.2.2, x.2.1)
  invFun x := (x.1, x.2.2, (positiveScale x.1)⁻¹ • x.2.1)
  left_inv x := by simp [inv_smul_smul₀ (positiveScale_pos x.1).ne']
  right_inv x := by simp [smul_inv_smul₀ (positiveScale_pos x.1).ne']
  measurable_toFun := measurable_fst.prodMk
    (((positiveScale_measurable.comp measurable_fst).smul measurable_snd.snd).prodMk measurable_snd.fst)
  measurable_invFun := measurable_fst.prodMk
    (measurable_snd.snd.prodMk ((positiveScale_measurable.comp measurable_fst).inv.smul measurable_snd.fst))

theorem parameterEquiv_pos {x : ScaledPoint V} (hx : 0 < x.1) :
    parameterEquiv V x = toParameter x := by
  change (x.1, positiveScale x.1 • x.2.2, x.2.1) = _
  rw [positiveScale, ite_eq_left hx]
  rfl

theorem parameterEquiv_map (ha : 0 < a) (b : ℝ) (hβ : 0 < β) (hw : Measurable w) :
    Measure.map (parameterEquiv V) ((scaledBase V a b).withDensity (scaledWeight β w)) =
      windowMeasure a b β w := by
  rw [← scaled_map ha b hβ hw]
  apply Measure.map_congr
  exact ((scaledBase_pos ha b).mono fun _ hx => parameterEquiv_pos hx).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem scaled_transfer (ha : 0 < a) (hβ : 0 < β) (hw : Measurable w)
    (hw₀ : ∀ u, 0 ≤ w u) (f : Parameter V → ℝ) (g : ScaledPoint V → ℝ)
    (he : ∀ x, 0 < x.1 → g x =
      w (toParameter x) * f (toParameter x) * shiftDensity β x.2.2 / x.1)
    (hi : Integrable g (scaledBase V a b)) :
    Integrable f (windowMeasure a b β w) ∧
      (∫ u, f u ∂windowMeasure a b β w) = ∫ x, g x ∂scaledBase V a b := by
  have hh : (fun x => (scaledWeight β w x).toReal • f (parameterEquiv V x))
      =ᵐ[scaledBase V a b] g := by
    filter_upwards [scaledBase_pos ha b] with x hx
    simp only [parameterEquiv_pos hx, scaledWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (hw₀ _), ENNReal.toReal_ofReal (shiftDensity_pos hβ _).le, ENNReal.toReal_ofReal
      (inv_nonneg.mpr hx.le), smul_eq_mul, he x hx]
    ring
  rw [← parameterEquiv_map ha b hβ hw]
  have hm := (parameterEquiv V).measurableEmbedding
  constructor
  · rw [hm.integrable_map_iff, integrable_withDensity_iff_integrable_smul'
      (scaledWeight_measurable β hw) (ae_of_all _ (scaledWeight_finite β w))]
    exact hi.congr hh.symm
  · rw [hm.integral_map, integral_withDensity_eq_integral_toReal_smul
      (scaledWeight_measurable β hw) (ae_of_all _ (scaledWeight_finite β w))]
    exact integral_congr_ae hh

theorem scaled_transfer_diagonal (ha : 0 < a) (hβ : 0 < β) (hw : Measurable w)
    (hw₀ : ∀ u, 0 < w u) (f : Parameter V → ℝ) (g : ScaledPoint V → ℝ)
    (he : ∀ x, 0 < x.1 → g x =
      w (toParameter x) * f (toParameter x) * shiftDensity β x.2.2 / x.1)
    (h : Diagonal (scaledBase V a b) g A) :
    Diagonal (windowMeasure a b β w) f A := by
  have hi := scaled_transfer ha hβ hw (fun u => (hw₀ u).le) f g he h.integrable
  refine ⟨?_,hi.1,hi.2.trans_le h.bound⟩
  rw [← parameterEquiv_map ha b hβ hw, (parameterEquiv V).measurableEmbedding.ae_map_iff]
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [scaledBase_pos ha b, h.nonneg] with x hx hg
  rw [parameterEquiv_pos hx]
  rw [he x hx] at hg
  rw [le_div_iff₀ hx, zero_mul] at hg
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hg
    (shiftDensity_pos hβ _)) (hw₀ _)

end Entangled.ContinuousGrid
