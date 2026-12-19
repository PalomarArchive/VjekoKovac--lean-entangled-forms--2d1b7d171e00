module

public import Entangled.PlaneRegularScalar
public import Entangled.PlaneColumnInactive

/-!
# Scalar admissibility and bounds at the model coordinates

The scalar kernel occupies one edge of the graph. Every other
coordinate drops out of the first and second variations.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Transport Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r i : V} (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (K : Fin (m+2) → Fin (m+2) → ℝ)

theorem scalar_admissible (hj : Joined G r i) :
    D.Admissible r β hα (fun _ => Reference.scalar r i K) := by
  let T := D.model r β hα (fun _ => Reference.scalar r i K)
  have hri : r ≠ i := by
    intro he
    obtain ⟨e,he'⟩ := hj
    have hl : G.left e ∈ ({r,i} : Set V) := by rw [he']; simp
    have hr : G.right e ∈ ({r,i} : Set V) := by rw [he']; simp
    simp [he] at hl hr
    exact G.distinct e (hl.trans hr.symm)
  refine ⟨fun _ _ _ => ?_, fun t p ht j => ?_, fun t p _ j hjr hni => ?_⟩
  · exact ((Reference.scalar_smooth r i K).comp contDiff_snd).contDiffAt
  · let R := T.R (t,p)
    change 0 ≤ (D.data (t,p)).1 * R.Q (Reference.scalar r i K) t p j j
    apply mul_nonneg (D.data_pos ht p).le
    by_cases h : j = r
    · rw [h, R.scalar_Q_row hri]
      refine mul_nonneg zero_le_two (sum_nonneg fun x _ =>
        mul_nonneg ?_ (sq_nonneg _))
      exact mul_nonneg (div_nonneg (D.data_coeff_pos ht p i x).le (D.data_pos ht p).le)
        (varianceMass_nonneg n m hα ht p i x)
    rw [Reference.Q, Reference.scalar_column r i K _ _
      (fun a => by simp [Reference.first, Ne.symm h]), mul_zero]
  · have hi : i ≠ j := by rintro rfl; exact hni hj
    let R := T.R (t,p)
    have h := R.inactive_of_ignore (Reference.scalar r i K) t p r j (by
      intro X Y h
      simp only [Reference.scalar, h i hi, h r hjr.symm])
    exact ⟨mul_eq_zero_of_right _ h.1, mul_eq_zero_of_right _ h.2.1, mul_eq_zero_of_right _ h.2.2⟩

theorem scalar_model_bounds (r i : V)
    (hK : ∀ a b, |K a b| ≤ 1) (hl : ∀ b, K 0 b = 0) (hr : ∀ a, K a 0 = 0)
    {t : ℝ} (ht : 0 < t) (p : V → ℝ) :
    let T := D.model r β hα (fun _ => Reference.scalar r i K)
    let B := (D.τ⁻¹ * 4^8)^3 * boundedPair n m t (p r) (p i)
    |T.energy ((t,p),(t,p))| ≤ B ∧ (∀ j, |T.current j ((t,p),(t,p))| ≤ 3 * B) ∧
      (∀ j, |T.P (t,p) j| ≤ 3 * B) ∧ (∀ j k, |T.Q (t,p) j k| ≤ 6 * B) := by
  intro T B
  have hu := shiftEnvelope_bounds D.unit D.e
  have hm : (D.data (t,p)).1 ≤ 1 :=
    (normal_bounds n (Ioc_subset_Icc_self D.cutoff) hu ht _ _).2
  have hh {x y : ℝ} (h : |x| ≤ y) : |(D.data (t,p)).1 * x| ≤ y := by
    rw [abs_mul, abs_of_pos (D.data_pos ht p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coneData_scalar_bound n (G.left D.e) (G.right D.e)
    ht p D.cutoff hu r i K hK hl hr hα
  exact ⟨hh h₀, fun j => hh (h₁ j), fun j => hh (h₂ j), fun j k => hh (h₃ j k)⟩

end Entangled.ContinuousGrid.WindowData
