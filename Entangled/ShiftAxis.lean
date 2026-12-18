module

public import Entangled.EnlargedExcess
public import Entangled.ShiftCone

/-!
# Iterating the one-dimensional budget in §6.1

The endpoint estimates use a single cone. To handle the two coordinates
of the normalizer, keep the two orders of averaging separate. In either
order, cone inclusion brings the inner weight back to its original
centre. Subtract the inner floor before integrating in the outer variable.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Real Cone

variable {m : ℕ}

def axisData (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (z : ℝ × (Fin 2 → ℝ)) : ℝ :=
  max τ (endpointMean n τ U z.1 (z.2 0) (z.2 1))

/-- The order which averages the row weight in the first variable. -/
def axis (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t p q : ℝ) : ℝ :=
  Cone.envelope (axisData n τ U) t ![p, q]

variable (n : ℕ) {τ t : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1) (ht : 0 < t)

private theorem measurable_pair_envelope {d : ℕ} {a B : ℝ}
    {f : ℝ × (Fin 2 → ℝ) → ℝ} (hf : Control f d a B) (h : 0 < t) :
    Measurable (fun z : ℝ × ℝ => Cone.envelope f t ![z.1, z.2]) := by
  let ψ (z : ℝ × ℝ) : ℝ × (Fin 2 → ℝ) := (t, ![z.1, z.2])
  have hc : Continuous ψ := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  apply Continuous.measurable
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (hf.continuousAt_envelope (z := ψ z) h).comp hc.continuousAt

include hτ hU

theorem axis_control : Control (axisData n τ U) 2 τ 1 := by
  refine ⟨hτ.1.le, fun _ _ _ => le_max_left _ _, ?_, ?_⟩
  · intro r hr v
    refine le_trans ?_ ((normal_control n (Ioc_subset_Icc_self hτ) hU).upper r hr v)
    exact max_le_max le_rfl (le_max_left _ _)
  intro r hr v h hh
  have hc : 1 ≤ (1+h/r)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  unfold axisData
  rw [mul_max_of_nonneg _ _ (zero_le_one.trans hc)]
  exact max_le_max (le_mul_of_one_le_left hτ.1.le hc)
    (endpointMean_scale n (Ioc_subset_Icc_self hτ) hU hr hh (v 0) (v 1))

include ht

theorem endpoint_measurable (i : Fin (m+2)) : Measurable (endpoint n τ U i t) := by
  apply Continuous.measurable
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let ψ (p : ℝ) : ℝ × (Fin 1 → ℝ) := (t, fun _ => p)
  have hc : Continuous ψ := by unfold ψ; fun_prop
  exact ((endpoint_control n (Ioc_subset_Icc_self hτ) hU i).continuousAt_envelope
    (z := ψ p) ht).comp hc.continuousAt

theorem normal_measurable : Measurable (Function.uncurry (normal n τ U t)) :=
  measurable_pair_envelope (normal_control n (Ioc_subset_Icc_self hτ) hU) ht

theorem axis_measurable : Measurable (Function.uncurry (axis n τ U t)) :=
  measurable_pair_envelope (axis_control n hτ hU) ht

theorem axis_bounds (p q : ℝ) : axis n τ U t p q ∈ Icc τ 1 :=
  (axis_control n hτ hU).bounds ht ![p, q]

theorem endpoint_excess (i : Fin (m+2)) (hi : Integrable (fun x => U i (symbol n m x))) :
    Integrable (fun p => endpoint n τ U i t p - τ/2) ∧
    (∫ p, endpoint n τ U i t p - τ/2) ≤ 80 * (∫ x, U i (symbol n m x)) * log (2/τ) := by
  rw [show (2:ℝ)/τ = 1/(τ/2) by ring]
  refine Heat.enlarged_excess (half_pos hτ.1) (by linarith [hτ.2])
    (endpoint_measurable n hτ hU ht i) (endpoint_bounds n (Ioc_subset_Icc_self hτ) hU i ht)
    hi (fun x => (hU i _).1) ?_
  intro x u hu hx
  obtain ⟨_,⟨⟨r,v⟩,hr,rfl⟩,h⟩ := exists_lt_of_lt_csSup
    ⟨_,mem_image_of_mem _ (mem_region _ _)⟩ hx
  change t + dist (fun _ : Fin 1 => x) v ≤ r at hr
  have hr0 : 0 < r := lt_of_lt_of_le (add_pos_of_pos_of_nonneg ht dist_nonneg) hr
  have hd : dist x (v 0) ≤ r :=
    (dist_pi_le_iff hr0.le).mp ((le_add_of_nonneg_left ht.le).trans hr) 0
  refine ⟨r,v 0,hr0,hd,?_⟩
  rw [← enlargedMass_sum_mul n m hr0 (v 0) (U i)]
  exact (lt_max_iff.mp h).resolve_left (not_lt.mpr hu.le)

/-- Dominating the two orders of convolution separately avoids any
independence assumption on the two endpoint weights. -/
theorem normal_sub_le_axes (p q : ℝ) :
    normal n τ U t p q - τ ≤
      (axis n τ U t p q - τ) + (axis n τ (Function.swap U) t q p - τ) := by
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  have ha := (axis_bounds n hτ hU ht p q).1
  have hb := (axis_bounds n hτ hU' ht q p).1
  apply sub_le_iff_le_add.mpr
  refine csSup_le ⟨_,mem_image_of_mem _ (mem_region _ _)⟩ ?_
  rintro _ ⟨⟨r,v⟩,hr,rfl⟩
  have h₁ : axisData n τ U (r,v) ≤ axis n τ U t p q :=
    le_csSup ((axis_control n hτ hU).bounded ht ![p,q]) (mem_image_of_mem _ hr)
  have he : (r, ![v 1, v 0]) ∈ Cone.region t ![q,p] := by
    change t + dist ![p,q] v ≤ r at hr
    change t + dist ![q,p] ![v 1,v 0] ≤ r
    have hl := le_sub_iff_add_le'.mpr hr
    have hpos := dist_nonneg.trans hl
    apply add_le_of_le_sub_left
    apply (dist_pi_le_iff hpos).mpr
    intro i
    fin_cases i
    · exact (dist_pi_le_iff hpos).mp hl 1
    · exact (dist_pi_le_iff hpos).mp hl 0
  have h₂ : axisData n τ (Function.swap U) (r, ![v 1, v 0]) ≤ axis n τ (Function.swap U) t q p :=
    le_csSup ((axis_control n hτ hU').bounded ht ![q,p]) (mem_image_of_mem _ he)
  have h₁' : endpointMean n τ U r (v 0) (v 1) ≤ axis n τ U t p q :=
    (le_max_right _ _).trans h₁
  have h₂' : endpointMean n τ (Function.swap U) r (v 1) (v 0) ≤ axis n τ (Function.swap U) t q p :=
    (le_max_right _ _).trans h₂
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem axis_excess (q : ℝ)
    (hi : Integrable (fun x => endpoint n τ U (symbol n m x) t q - τ/2)) :
    Integrable (fun p => axis n τ U t p q - τ) ∧
    (∫ p, axis n τ U t p q - τ) ≤
      80 * (∫ x, endpoint n τ U (symbol n m x) t q - τ/2) * log (2/τ) := by
  let w (p : ℝ) := axis n τ U t p q - τ/2
  have hw : Measurable w :=
    ((axis_measurable n hτ hU ht).comp (measurable_id.prodMk measurable_const)).sub_const _
  have hb (p : ℝ) : w p ∈ Icc (τ/2) 1 := by
    obtain ⟨h₁,h₂⟩ := axis_bounds n hτ hU ht p q
    unfold w
    exact ⟨by linarith, by linarith [hτ.1]⟩
  have hn (x : ℝ) : 0 ≤ endpoint n τ U (symbol n m x) t q - τ/2 :=
    sub_nonneg.mpr (endpoint_bounds n (Ioc_subset_Icc_self hτ) hU _ ht q).1
  have hw' (p : ℝ) : axis n τ U t p q - τ = w p - τ/2 := by unfold w; ring
  simp_rw [hw', show (2:ℝ)/τ = 1/(τ/2) by ring]
  refine Heat.enlarged_excess (half_pos hτ.1) (by linarith [hτ.2]) hw hb hi hn ?_
  intro p u hu hp
  have hup : u + τ/2 < axis n τ U t p q := lt_sub_iff_add_lt.mp hp
  obtain ⟨_,⟨⟨r,v⟩,hr,rfl⟩,h⟩ := exists_lt_of_lt_csSup
    ⟨_,mem_image_of_mem _ (mem_region _ _)⟩ hup
  change t + dist ![p,q] v ≤ r at hr
  have hr0 : 0 < r := lt_of_lt_of_le (add_pos_of_pos_of_nonneg ht dist_nonneg) hr
  have dp : dist p (v 0) ≤ r :=
    (dist_pi_le_iff hr0.le).mp ((le_add_of_nonneg_left ht.le).trans hr) 0
  have dq : t + dist (fun _ : Fin 1 => q) (fun _ => v 1) ≤ r := by
    apply add_le_of_le_sub_left
    have hl := le_sub_iff_add_le'.mpr hr
    have hpos := dist_nonneg.trans hl
    exact (dist_pi_le_iff hpos).mpr fun _ => (dist_pi_le_iff hpos).mp hl 1
  have hnest (i : Fin (m+2)) : endpoint n τ U i r (v 1) ≤ endpoint n τ U i t q :=
    (endpoint_control n (Ioc_subset_Icc_self hτ) hU i).nested ht _ _ dq
  refine ⟨r, v 0, hr0, dp, ?_⟩
  have hmean : u + τ/2 < endpointMean n τ U r (v 0) (v 1) :=
    (lt_max_iff.mp h).resolve_left (by linarith)
  rw [← enlargedMass_sum_mul n m hr0 (v 0) (fun i => endpoint n τ U i t q - τ/2)]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, enlargedMass_sum n m hr0, one_mul]
  apply lt_sub_iff_add_lt.mpr
  exact lt_of_lt_of_le hmean (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hnest i) (enlargedMass_nonneg n m hr0 _ _))

end Entangled.ContinuousGrid
