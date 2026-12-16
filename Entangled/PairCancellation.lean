module

public import Entangled.ContinuousPair

@[expose] public section

/-!
# Cancellation for the two-edge continuous estimate

A selected vertex exists on each edge. When neither factor vanishes, fixing
a nonzero value of the opposite kernel shows that the corresponding marginal
of this kernel vanishes. The total integral then vanishes by Fubini.
-/

noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap

private theorem pair_selects (P : Set (Bool × Bool)) (hP : Selected pairGraph P) (e : Bool) :
    ∃ b, (e,b) ∈ P := by
  obtain ⟨⟨a,b⟩, h, hne⟩ := Set.not_subset.mp (hP (!e))
  use b
  have he : a = e := by
    cases a <;> cases b <;> cases e <;> simp [pairGraph] at hne ⊢
  rwa [← he]

private def joinPlanes (x y : Plane) (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then y.2 else y.1) else (if i.2 then x.2 else x.1)

private def slice (b : Bool) (x : Plane) (s : ℝ) : Plane :=
  if b then (x.1, s) else (s, x.2)

private theorem plane_mean (ψ : 𝓢(Plane, ℂ)) (b : Bool)
    (h : ∀ x : Plane, (∫ s : ℝ, ψ (slice b x s)) = 0) : (∫ x, ψ x) = 0 := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hi : Integrable ψ (volume.prod volume) := ψ.integrable (μ := volume)
  rw [Measure.volume_eq_prod]
  cases b
  · rw [integral_prod_symm ψ hi]
    have h' (y : ℝ) : (∫ x, ψ (x,y)) = 0 := h (0,y)
    simp_rw [h', integral_zero]
  · rw [integral_prod ψ hi]
    have h' (x : ℝ) : (∫ y, ψ (x,y)) = 0 := h (x,0)
    simp_rw [h', integral_zero]

/-- Selection and the paper's coordinate cancellation imply the mean-zero
hypotheses for the square functions, unless the product kernel is zero. -/
theorem pair_admissible_mean (φ : Family (Bool × Bool)) (ψ χ : 𝓢(Plane, ℂ))
    (P : Set (Bool × Bool)) (hP : Selected pairGraph P)
    (ha : Admissible P φ) (hφ : PairKernel φ ψ χ) :
    ((∫ v, ψ v) = 0 ∧ (∫ v, χ v) = 0) ∨ ψ = 0 ∨ χ = 0 := by
  by_cases hψ : ψ = 0
  · exact .inr (.inl hψ)
  by_cases hχ : χ = 0
  · exact .inr (.inr hχ)
  left
  constructor
  · obtain ⟨b, hb⟩ := pair_selects P hP false
    obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 0 := by
      by_contra! h
      exact hχ (SchwartzMap.ext h)
    apply plane_mean ψ b
    intro x
    have hc := ha.cancel 0 1 zero_lt_one (false,b) hb (joinPlanes x y)
    apply (mul_eq_zero_iff_right hy).mp
    rw [← integral_mul_const]
    simp_rw [hφ 0 1 zero_lt_one] at hc
    cases b <;> simpa [Function.update, slice, joinPlanes] using hc
  · obtain ⟨b, hb⟩ := pair_selects P hP true
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra! h
      exact hψ (SchwartzMap.ext h)
    apply plane_mean χ b
    intro y
    have hc := ha.cancel 0 1 zero_lt_one (true,b) hb (joinPlanes x y)
    apply (mul_eq_zero_iff_left hx).mp
    rw [← integral_const_mul]
    simp_rw [hφ 0 1 zero_lt_one] at hc
    cases b <;> simpa [Function.update, slice, joinPlanes] using hc

/-- An admissible realization of every separated kernel whose two edge
factors have mean zero in their first coordinates, at every second coordinate. -/
theorem exists_admissible_pair (ψ χ : 𝓢(Plane, ℂ))
    (hψ : ∀ y, (∫ x, ψ (x,y)) = 0) (hχ : ∀ y, (∫ x, χ (x,y)) = 0) :
    ∃ (P : Set (Bool × Bool)) (K : 𝓢((Bool × Bool) → ℝ, ℂ)),
      Selected pairGraph P ∧ Admissible P (fun _ _ ↦ K) ∧ PairKernel (fun _ _ ↦ K) ψ χ := by
  obtain ⟨K, hK⟩ := exists_pairKernel ψ χ
  refine ⟨{(false,false), (true,false)}, K, ?_, ?_, hK⟩
  · intro e he
    have H := he (show (!e, false) ∈ ({(false,false), (true,false)} : Set (Bool × Bool))
      by cases e <;> simp)
    cases e <;> simp [pairGraph] at H
  · refine ⟨K.continuous.measurable.comp (measurable_snd.comp measurable_snd),
      fun k n ↦ ⟨SchwartzMap.seminorm ℝ k n K, fun _ _ _ ↦ le_rfl⟩, ?_⟩
    intro z T hT i hi v
    have hk (u) : K u = ψ (u (false,false), u (false,true)) * χ (u (true,false), u (true,true)) :=
      hK z T hT u
    simp_rw [hk]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl
    · simp [Function.update, integral_mul_const, hψ]
    · simp [Function.update, integral_const_mul, hχ]

end Entangled
