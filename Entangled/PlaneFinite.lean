module

public import Entangled.PlaneGrowth
public import Entangled.PlaneIBPMeasurable
public import Entangled.PlaneIBPResidual

/-!
# Justifying all signed integrals

The nonuniform growth bound handles the undifferentiated terms and
the frozen Gaussian variations. The scaled error budget controls the
remaining terms without ever taking a second derivative of an envelope.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a b t A C : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m}


private theorem rescale_abs {q d e k w u : ℝ} (ht : 0 < t) (hd : 0 < d)
    (h : |q| ≤ e + k * (u * w)) :
    |q * d / t| ≤ e * d / t + k * (w * (u * d) / t) := by
  rw [abs_div, abs_of_pos ht, abs_mul, abs_of_pos hd]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hd.le) ht.le).trans_eq
    (by ring)

theorem Admissible.finite (h : D.Admissible r β hα F) (ha : 0 < a) (hβ : 0 < β)
    {R : ℝ≥0∞} (hR : R < ∞) (hr : (D.model r β hα F).Regularity a b)
    (he : (D.model r β hα F).ErrorBound a b R)
    (g : (D.model r β hα F).Growth a b) : (D.model r β hα F).FiniteWindow a b := by
  let T := D.model r β hα F
  let N := (Fintype.card V : ℝ)
  let K := Reference.velocityCost L * (1+β)
  have hk : 0 ≤ K := mul_nonneg (zero_le_one.trans (Reference.velocityCost_one L)) (by positivity)
  have hv : ∀ i j, |T.vel i j| ≤ K := fun i j => D.velocityBound r β hα F i j hβ.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine T.integrable_of_error ha hβ hR he _ _ (h.change_aesm ha b)
      (g.window.const_mul (3*N)) ?_
    filter_upwards [hr.good, ae_restrict_mem measurableSet_Ioc] with t hs ht
    have ht' := ha.trans ht.1
    filter_upwards [hs] with x hx
    have hd := g.dominates t (point L t x).2 ht'
    have hα' (i : V) : |(T.R (point T.L t x)).α i| ≤ 2 :=
      (abs_of_pos ((T.R _).pos i)).trans_le (hα i).2
    have hq := rescale_abs ht' (shiftDensity_pos hβ x.2) (T.rate_bound ht' hx hd hα')
    rw [mul_assoc t, mul_div_cancel_left₀ _ ht'.ne'] at hq
    exact hq
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := ha.trans ht.1
    refine (g.slices t ht').mono' (h.current_aesm ht' i) (ae_of_all _ fun x => ?_)
    have hd := g.dominates t (point L t x).2 ht'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (shiftDensity_pos (show 0 < (D.model r β hα F).β from hβ) _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hd.first i).trans
      (le_mul_of_one_le_right hd.pos (shiftForce_one _))) (shiftDensity_pos hβ _).le
  · intro i
    refine T.integrable_of_error ha hβ hR he _ _ (h.flow_aesm ha b i)
      (g.window.const_mul (2 + (N+1)*K)) ?_
    filter_upwards [hr.good, ae_restrict_mem measurableSet_Ioc] with t hs ht
    have ht' := ha.trans ht.1
    filter_upwards [hs] with x hx
    have hd := g.dominates t (point L t x).2 ht'
    exact rescale_abs ht' (shiftDensity_pos hβ x.2) (T.flow_bound ht' hx hd hk hv i)
  · refine (g.window.const_mul (N * (1 + N * K))).mono' (h.heat_aesm ha b) ?_
    filter_upwards [scaledBase_pos ha b] with p hp
    have hd := g.dominates p.1 (point L p.1 p.2).2 hp
    have hq := T.heat_bound hd hk hv
    rw [Real.norm_eq_abs, T.integrand_eq, abs_div, abs_of_pos hp, abs_mul,
      abs_of_pos (shiftDensity_pos (show 0 < T.β from hβ) _)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (shiftDensity_pos (show 0 < T.β from hβ) _).le) hp.le).trans_eq ?_
    dsimp only [T, N, point, model] at *
    ring

end Entangled.ContinuousGrid.WindowData
