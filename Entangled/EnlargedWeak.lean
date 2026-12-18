module

public import Entangled.EnlargedDensity
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Weak (1,1) estimate for the nontangential kernel averages

For the one-dimensional estimate of §6.1 we first dominate every translated
average in a cone by centred interval averages. Then we extract disjoint
intervals by Vitali's lemma. The bad set need not be measurable.
-/

@[expose] public noncomputable section
namespace Entangled.Heat

open MeasureTheory Metric Set
open scoped ENNReal

variable {f : ℝ → ℝ} {a x p t : ℝ}

private theorem annulus_cost (ht : 0 < t) (ha : 0 ≤ a) (j : ℕ) :
    (5/2/t * (((j:ℝ)+1)^3)⁻¹) * (a * (((j:ℝ)+2)*t)) ≤
      10*a/((j:ℝ)+1) - 10*a/(((j+1:ℕ):ℝ)+1) := by
  push_cast
  rw [show (j:ℝ)+1+1 = j+2 by ring]
  calc
    _ = a * (5/2*((j:ℝ)+2) / ((j:ℝ)+1)^3) := by field_simp
    _ ≤ a * (10/((j:ℝ)+1) - 10/((j:ℝ)+2)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      field_simp
      nlinarith [(show 0 ≤ (j:ℝ) by positivity)]
    _ = _ := by ring

/-- A bound for the mass of all balls centered at x bounds the integral
at every scale and every admissible displacement of the centre. -/
theorem enlarged_of_ball_bounds (hf : Integrable f) (hn : ∀ y, 0 ≤ f y) (ha : 0 ≤ a)
    (hball : ∀ r : ℝ, 0 < r → (∫ y in ball x r, f y) ≤ a*r)
    (ht : 0 < t) (hd : dist x p ≤ t) :
    (∫ y, enlarged t (y-p) * f y) ≤ 10*a := by
  let c (j : ℕ) := (5:ℝ)/2/t * (((j:ℝ)+1)^3)⁻¹
  let s (j : ℕ) := ball x (((j:ℝ)+2)*t)
  let F (j : ℕ) (y : ℝ) :=
    ENNReal.ofReal (c j) * (s j).indicator (fun z => ENNReal.ofReal (f z)) y
  have hm (j : ℕ) : AEMeasurable (F j) volume :=
    aemeasurable_const.mul (hf.1.aemeasurable.ennreal_ofReal.indicator measurableSet_ball)
  have hc (j : ℕ) : 0 ≤ c j := by unfold c; positivity
  have hpoint (y : ℝ) :
      ENNReal.ofReal (enlarged t (y-p) * f y) ≤ ∑' j, F j y := by
    let j := ⌊|y-p|/t⌋₊
    have hl : (j:ℝ) ≤ |y-p|/t := Nat.floor_le (by positivity)
    have hu : |y-p| < ((j:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    have hy : y ∈ s j := by
      rw [dist_comm, Real.dist_eq] at hd
      change dist y x < _
      have h := dist_triangle y p x
      simp only [Real.dist_eq] at h ⊢
      linarith
    have hk : enlarged t (y-p) ≤ c j := by
      unfold c enlarged
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply inv_anti₀ (by positivity)
      rw [add_comm 1]
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_left hl 1) 3).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by norm_num))
    refine le_trans ?_ (ENNReal.le_tsum (f := fun j => F j y) j)
    unfold F
    rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (hc j)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk (hn y))
  have hcost (j : ℕ) : (∫⁻ y, F j y) ≤
      ENNReal.ofReal (10*a/((j:ℝ)+1) - 10*a/(((j+1:ℕ):ℝ)+1)) := by
    unfold F
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hn),
      ← ENNReal.ofReal_mul (hc j)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (hball (((j:ℝ)+2)*t) (by positivity)) (hc j)).trans (annulus_cost ht ha j))
  by_cases hi : Integrable (fun y => enlarged t (y-p) * f y)
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 10*a)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (fun y => mul_nonneg (enlarged_pos ht _).le (hn y)))]
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_tsum hm]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    let u (j : ℕ) := 10*a/((j:ℝ)+1)
    have hu (j : ℕ) : 0 ≤ u j - u (j+1) := by
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
    refine (Finset.sum_le_sum (fun j _ => hcost j)).trans ?_
    change (∑ j ∈ Finset.range N, ENNReal.ofReal (u j - u (j+1))) ≤ _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hu j), Finset.sum_range_sub']
    exact ENNReal.ofReal_le_ofReal ((sub_le_self _ (by unfold u; positivity)).trans_eq (by simp [u]))
  · rw [integral_undef hi]
    positivity


/-- The weak estimate for a collection of centres with a witnessing
ball at each centre. The radius is bounded by the total mass divided
by the threshold. This permits a single application of Vitali. -/
theorem weak_balls (hf : Integrable f) (hn : ∀ y, 0 ≤ f y) (ha : 0 < a)
    (S : Set ℝ) (hw : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ a*r < ∫ y in ball x r, f y) :
    volume S ≤ ENNReal.ofReal (8/a) * ENNReal.ofReal (∫ y, f y) := by
  classical
  choose! r hr hw' using hw
  have hb (x : ℝ) (hx : x ∈ S) : r x ≤ (∫ y, f y) / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact (hw' x hx).le.trans (setIntegral_le_integral hf (ae_of_all _ hn))
  obtain ⟨U,hU,hdis,hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id r _ hb 4 (by norm_num)
  simp only [id_eq] at hdis hcov
  have hc : U.Countable := hdis.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (hr x (hU hx))⟩)
  have he : S ⊆ ⋃ x ∈ U, ball x (4*r x) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcov x hx
    exact mem_biUnion hy (hxy (mem_ball_self (hr x hx)))
  have hmass (x : U) : volume (ball (x : ℝ) (4*r x)) ≤ ENNReal.ofReal (8/a) *
      ∫⁻ y in ball (x : ℝ) (r x), ENNReal.ofReal (f y) := by
    rw [Real.volume_ball, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hn),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw' x (hU x.2)).le (by positivity))
    exact le_of_eq (by field_simp; ring)
  refine (measure_mono he).trans ((measure_biUnion_le volume hc _).trans ?_)
  refine (ENNReal.tsum_le_tsum hmass).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_biUnion hc (fun _ _ => measurableSet_ball) hdis,
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Weak (1,1) uniformly over all positive scales and shifts no larger
than the scale. This also applies to a level set of a cone supremum. -/
theorem enlarged_weak (hf : Integrable f) (hn : ∀ y, 0 ≤ f y) {u : ℝ} (hu : 0 < u)
    (S : Set ℝ) (hw : ∀ x ∈ S, ∃ t p : ℝ, 0 < t ∧ dist x p ≤ t ∧
      u < ∫ y, enlarged t (y-p) * f y) :
    volume S ≤ ENNReal.ofReal (80 * (∫ y, f y) / u) := by
  have ha : 0 < u/10 := by positivity
  refine (weak_balls hf hn ha S ?_).trans_eq ?_
  · intro x hx
    obtain ⟨t,p,ht,hd,h⟩ := hw x hx
    by_contra! hsmall
    have hh := enlarged_of_ball_bounds hf hn ha.le hsmall ht hd
    linarith
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end Entangled.Heat
