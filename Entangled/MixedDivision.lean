module

public import Entangled.ShiftForward
public import Entangled.Heat
public import Entangled.Division

/-!
# Cancellation and simultaneous division in the Fourier variables

The function ψ in `fourier_factor` is the frequency-side factor in §6.3.
We divide the transform directly along all selected coordinates. At each
step the quotient vanishes on the remaining hyperplanes by continuity.
The seminorm order required of the original kernel is uniform in the
kernel and independent of the bound on its seminorms.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory Real Filter
open scoped SchwartzMap Topology

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Division in one coordinate preserves zeros on the other coordinate
hyperplanes, including at the intersections of the hyperplanes. -/
private theorem divide_preserves_zero {i j : V} (hji : j ≠ i)
    {f g : 𝓢(V → ℝ, ℂ)} (he : ∀ x : V → ℝ, x i • g x = f x)
    (hj : ∀ x : V → ℝ, x j = 0 → f x = 0)
    (x : V → ℝ) (hx : x j = 0) : g x = 0 := by
  have hz (t : ℝ) (ht : t ≠ 0) : g (Function.update x i t) = 0 := by
    have hh := he (Function.update x i t)
    rw [hj _ (by rw [Function.update_of_ne hji, hx]), Function.update_self] at hh
    exact (smul_eq_zero.mp hh).resolve_left ht
  by_cases h : x i = 0
  · have hc : Continuous (fun t : ℝ => g (Function.update x i t)) :=
      g.continuous.comp (show Continuous (Function.update x i) by
        apply continuous_pi
        intro j
        by_cases hj : j = i
        · subst j
          simp only [Function.update_self]
          exact continuous_id
        · simp only [Function.update_of_ne hj]
          exact continuous_const)
    have ht := (hc.tendsto (x i)).mono_left
      (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    simp only [Function.update_eq_self] at ht
    rw [h] at ht
    apply tendsto_nhds_unique ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hz t (Set.mem_compl_singleton_iff.mp ht)).symm
  · simpa only [Function.update_eq_self] using hz (x i) h

/-- Iterate the one-coordinate estimate in the required seminorm order. -/
private theorem divide_all (P : Finset V) (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n f ≤ B) →
      (∀ i ∈ P, ∀ x : V → ℝ, x i = 0 → f x = 0) →
      ∃ g : 𝓢(V → ℝ, ℂ), (∀ x, f x = (∏ i ∈ P, (x i : ℂ)) * g x) ∧
        (∀ k ≤ m, ∀ n ≤ m, SchwartzMap.seminorm ℝ k n g ≤ C*B) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨m, 1, zero_le_one, ?_⟩
    intro f B _ hf _
    exact ⟨f, fun x => by simp, by simpa only [one_mul] using hf⟩
  | @insert i P hi ih =>
    obtain ⟨r, A, ha, huv⟩ := ih
    obtain ⟨d, C, hc, hq⟩ := division_coordinate i r
    refine ⟨d, A*C, mul_nonneg ha hc, ?_⟩
    intro f B hb hf hz
    obtain ⟨u, heu, hu⟩ := hq f B hb hf (hz i (Finset.mem_insert_self _ _))
    have hz' : ∀ j ∈ P, ∀ x : V → ℝ, x j = 0 → u x = 0 := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact divide_preserves_zero hji heu (hz j (Finset.mem_insert_of_mem hj))
    obtain ⟨v, hev, hv⟩ := huv u (C*B) (mul_nonneg hc hb) hu hz'
    refine ⟨v, fun x => ?_, by rwa [mul_assoc]⟩
    rw [← heu, Complex.real_smul, hev, Finset.prod_insert hi, mul_assoc]

/-- Frequency-side mixed primitive, with uniform finite seminorm bounds.
This provides the numerator factorisation used to extend the quotient
across the zeros of `Heat.q`. -/
theorem fourier_factor (P : Finset V) (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n f ≤ B) →
      (∀ i ∈ P, ∀ v, (∫ s : ℝ, f (Function.update v i s)) = 0) →
      ∃ ψ : 𝓢(V → ℝ, ℂ), (∀ x, piFourier f x = Heat.symbol P x * ψ x) ∧
        (∀ k ≤ m, ∀ n ≤ m, SchwartzMap.seminorm ℝ k n ψ ≤ C*B) := by
  let c : ℂ := 2 * π * Complex.I
  let a := c ^ P.card
  have ha : a ≠ 0 := pow_ne_zero _ (by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero)
  let L : 𝓢(V → ℝ, ℂ) →L[ℝ] 𝓢(V → ℝ, ℂ) :=
    a⁻¹ • (ContinuousLinearMap.id ℝ 𝓢(V → ℝ, ℂ))
  obtain ⟨r, A, hA, hL⟩ := clm_finite_order L m
  obtain ⟨s, C, hC, hdiv⟩ := divide_all P r
  obtain ⟨d, D, hD, hF⟩ := clm_finite_order (piForward (V := V)) s
  refine ⟨d, A * (C * D), by positivity, ?_⟩
  intro f B hb hf hc
  obtain ⟨g, hg, hgb⟩ := hdiv (piForward f) (D * B) (mul_nonneg hD hb) (hF f B hb hf)
    (fun i hi => piForward_zero f i (hc i hi))
  refine ⟨L g, fun x => ?_, ?_⟩
  · rw [← piForward_apply, hg, Heat.symbol, Finset.prod_mul_distrib, Finset.prod_const]
    change _ = (a * _) * (a⁻¹ * g x)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha, one_mul]
  · rw [mul_assoc, mul_assoc]
    exact hL g _ (by positivity) hgb

end Entangled.Transfer
