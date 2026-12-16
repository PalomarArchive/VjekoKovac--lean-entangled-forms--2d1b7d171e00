module

public import Entangled.ExponentialLp
public import Entangled.Continuous

@[expose] public section

/-!
# Single-leaf wavelet bound with transverse centers

The wavelet acts only on the first coordinate of the oriented edge. We
integrate out the second coordinate after the square-function bound and
retain the determinant of the original edge map.
-/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set Real Module Filter
open scoped ENNReal

def edgeWave (g : Plane → ℂ) (t : ℝ) (p : Plane) :=
  ∫ s : ℝ, g (p.1 + t * s, p.2) * (W s : ℂ)

theorem measurable_edgeWave {g : Plane → ℂ} (hm : Measurable g) :
    Measurable (Function.uncurry (edgeWave g)) := by
  have hh : StronglyMeasurable (fun u : (ℝ × Plane) × ℝ =>
      g (u.1.2.1 + u.1.1 * u.2, u.1.2.2) * (W u.2 : ℂ)) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (hh.integral_prod_right' (ν := volume)).measurable

theorem memLp_slices (g : Plane → ℂ) (hm : Measurable g) (hg : MemLp g 2 volume) :
    ∀ᵐ y ∂volume, MemLp (fun x => g (x,y)) 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [Measure.volume_eq_prod] at hi
  filter_upwards [hi.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hy

set_option maxHeartbeats 600000 in
/-- First apply the one-dimensional square-function estimate on almost
every horizontal slice. All scale and space integrals are nonnegative. -/
theorem edge_square (g : Plane → ℂ) (hm : Measurable g) (hg : MemLp g 2 volume) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ p, ‖edgeWave g t p‖ₑ ^ 2) * ENNReal.ofReal t⁻¹) ≤
      eLpNorm g 2 volume ^ 2 := by
  let a := fun (t : ℝ) (p : Plane) => ‖edgeWave g t p‖ₑ ^ 2
  have ha : Measurable (Function.uncurry a) := (measurable_edgeWave hm).enorm.pow_const (2 : ℕ)
  have hi (t : ℝ) : (∫⁻ p, a t p) = ∫⁻ y : ℝ, ∫⁻ x : ℝ, a t (x,y) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_symm _ ((ha.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  let b := fun t y : ℝ => (∫⁻ x : ℝ, a t (x,y)) * ENNReal.ofReal t⁻¹
  have hb : Measurable (Function.uncurry b) := by
    have hu : Measurable (fun u : (ℝ × ℝ) × ℝ => a u.1.1 (u.2, u.1.2)) :=
      ha.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact (hu.lintegral_prod_right' (ν := volume)).mul measurable_fst.inv.ennreal_ofReal
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, b t y := by
      refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
      change (∫⁻ p, a t p) * ENNReal.ofReal t⁻¹ = _
      rw [hi]
      exact (lintegral_mul_const' (ENNReal.ofReal t⁻¹) (fun y => ∫⁻ x, a t (x,y))
        ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ y, ∫⁻ t in Ioi (0 : ℝ), b t y := lintegral_lintegral_swap hb.aemeasurable
    _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖g (x,y)‖ₑ ^ 2 := by
      apply lintegral_mono_ae
      filter_upwards [memLp_slices g hm hg] with y hy
      exact (square_bound (fun x => g (x,y)) hy).trans_eq (norm_sq_eq hy)
    _ = _ := by
      rw [norm_sq_eq hg, Measure.volume_eq_prod]
      exact (lintegral_prod_symm _ ((hm.enorm.pow_const (2 : ℕ)).aemeasurable)).symm

variable {V E : Type} [Fintype E]

/-- Every oriented edge admits the estimate, with arbitrary fixed shifts
of its two centers measured in units of the scale. -/
theorem leaf_square (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (e : E) (g : Plane → ℂ) (hm : Measurable g) (hg : MemLp g 2 volume) (u : V → ℝ) :
    (∫⁻ T in Ioi (0 : ℝ), (∫⁻ z : Plane,
      ‖∫ s : ℝ, g (L (G.left e) z + T * (u (G.left e) + s),
        L (G.right e) z + T * u (G.right e)) * (W s : ℂ)‖ₑ ^ 2) * ENNReal.ofReal T⁻¹) ≤
      jac G L e * eLpNorm g 2 volume ^ 2 := by
  have hmap (T : ℝ) :
      (∫⁻ z : Plane, ‖∫ s : ℝ, g (L (G.left e) z + T * (u (G.left e) + s),
          L (G.right e) z + T * u (G.right e)) * (W s : ℂ)‖ₑ ^ 2) =
      jac G L e * ∫⁻ p : Plane, ‖edgeWave g T p‖ₑ ^ 2 := by
    let A := fun z => edge G e (coord L T z u)
    have hA : Measurable A := (measurable_edge G e).comp ((measurable_center L).add_const _)
    have hf : Measurable (fun p => ‖edgeWave g T p‖ₑ ^ 2) :=
      ((measurable_edgeWave hm).comp (measurable_const.prodMk measurable_id)).enorm.pow_const _
    rw [← smul_eq_mul (jac G L e), ← lintegral_smul_measure, ← affine_edge_map G L ht T u e, lintegral_map hf hA]
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [A, edgeWave, edge, coord, center, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mul_add, add_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (edge_square g hm hg) (jac G L e))
  simp_rw [hmap, mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Entangled.Exponential
