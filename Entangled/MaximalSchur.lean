module

public import Entangled.MaximalMotion

/-!
# The exceptional kernel and the two changed densities

All integrals below are with respect to the original probability measures,
with each Radon–Nikodym derivative displayed in the integrand. This keeps
the cancellation identities valid pointwise, including at the cutoffs.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real

variable {V : Type} {q : ℕ} {u : Plane → ℝ} {τ : ℝ} {a b : V}

theorem m_pos (u : Plane → ℝ) (i j : V) (ht : 0 < τ) (t : Path V q) :
    0 < m u i j τ t := ht.trans_le (m_lo _ _ _ _ _)

/-- The input distinguished by the smallest support after the change
of measure. Here `u = ‖U‖` in the application. -/
def S (u : Plane → ℝ) (U : Plane → ℂ) (a b : V) (τ : ℝ) (t : Path V q) (z : Plane) : ℂ :=
  (m u a b τ t / (W u b τ t z.1 * W (u ∘ Prod.swap) a τ t z.2)) • U z

theorem norm_S {U : Plane → ℂ} (hU : ∀ z, ‖U z‖ = u z)
    (ht : 0 < τ) (a b : V) (t : Path V q) (z : Plane) :
    ‖S u U a b τ t z‖ =
      m u a b τ t / (W u b τ t z.1 * W (u ∘ Prod.swap) a τ t z.2) * u z := by
  rw [S, norm_smul, hU, Real.norm_of_nonneg (div_nonneg (m_pos u a b ht t).le
    (mul_nonneg (W_pos _ _ ht t _).le (W_pos _ _ ht t _).le))]

theorem S_meas (hq : 2 ≤ q) (hu : UnitBound u) {U : Plane → ℂ} (hU : Measurable U)
    (a b : V) (τ : ℝ) (t : Path V q) : Measurable (S u U a b τ t) :=
  (measurable_const.div (((W_meas hq hu b τ t).comp measurable_fst).mul
    ((W_meas hq hu.swap a τ t).comp measurable_snd))).smul hU

/-- The paper's bound K holds with C₀ = 4 for the dyadic weights. -/
theorem S_bound (hq : 2 ≤ q) (hu : UnitBound u) {U : Plane → ℂ}
    (hU : ∀ z, ‖U z‖ = u z) (ht : 0 < τ) (hs : τ ≤ 1) (a b : V)
    (t : Path V q) (z : Plane) : ‖S u U a b τ t z‖ ≤ 4 / τ^2 := by
  rw [norm_S hU ht, div_mul_eq_mul_div]
  have hl := W_lo u b τ t z.1
  have hr := W_lo (u ∘ Prod.swap) a τ t z.2
  have hm := mul_le_mul (m_hi hq hu ht hs a b t) (hu.hi z) (hu.lo _) zero_le_one
  have hw := mul_le_mul hl hr (half_pos ht).le ((half_pos ht).le.trans hl)
  have he : 4 / τ^2 = 1 / (τ/2 * (τ/2)) := by field_simp; norm_num
  rw [he]
  exact div_le_div₀ zero_le_one (by simpa using hm) (by positivity) hw

variable [DecidableEq V]

/-- The new density relative to the original probability measure. -/
def γ (u : Plane → ℝ) (a b : V) (τ : ℝ) (t : Path V q) (i : V) : ℝ → ℝ :=
  if i = a then fun x => W u b τ t x / m u a b τ t
  else if i = b then fun x => W (u ∘ Prod.swap) a τ t x / m u a b τ t
  else fun _ => 1

/-- The part above the cutoff for a vertex, zero for an ordinary vertex. -/
def excess (u : Plane → ℝ) (a b : V) (τ : ℝ) (t : Path V q) (i : V) : ℝ → ℝ :=
  if i = a then fun x => W u b τ t x - τ/2
  else if i = b then fun x => W (u ∘ Prod.swap) a τ t x - τ/2
  else fun _ => 0

theorem γ_pos (u : Plane → ℝ) (a b : V) (ht : 0 < τ) (t : Path V q) (i : V) (x : ℝ) :
    0 < γ u a b τ t i x := by
  unfold γ
  split_ifs
  · exact div_pos (W_pos _ _ ht t _) (m_pos _ _ _ ht t)
  · exact div_pos (W_pos _ _ ht t _) (m_pos _ _ _ ht t)
  · exact zero_lt_one

theorem excess_nonneg (u : Plane → ℝ) (a b : V) (τ : ℝ) (t : Path V q) (i : V) (x : ℝ) :
    0 ≤ excess u a b τ t i x := by
  unfold excess
  split_ifs
  · exact sub_nonneg.mpr (W_lo _ _ _ t _)
  · exact sub_nonneg.mpr (W_lo _ _ _ t _)
  · exact le_rfl

theorem γ_int (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (i : V) : Integrable (γ u a b τ t i) (I i t) := by
  have := prob hq i t
  unfold γ
  split_ifs
  · exact (W_int hq hu ht hs i b t t).div_const _
  · exact (W_int hq hu.swap ht hs i a t t).div_const _
  · exact integrable_const _

theorem excess_int (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (i : V) : Integrable (excess u a b τ t i) (I i t) := by
  have := prob hq i t
  unfold excess
  split_ifs
  · exact (W_int hq hu ht hs i b t t).sub (integrable_const _)
  · exact (W_int hq hu.swap ht hs i a t t).sub (integrable_const _)
  · exact integrable_const _

theorem γ_mass (hq : 2 ≤ q) (u : Plane → ℝ) (a b : V) (ht : 0 < τ)
    (t : Path V q) (i : V) : (∫ x, γ u a b τ t i x ∂I i t) ≤ 1 := by
  have := prob hq i t
  unfold γ
  split_ifs with ha hb
  · subst i
    rw [integral_div]
    exact (div_le_one (m_pos _ _ _ ht t)).mpr (W_mean_le_m _ _ _ _ _)
  · subst i
    rw [integral_div]
    exact (div_le_one (m_pos _ _ _ ht t)).mpr (W_swap_mean_le_m _ _ _ _ _)
  · simp

theorem γ_cutoff (u : Plane → ℝ) (a b : V) (ht : 0 < τ) (t : Path V q) (i : V) (x : ℝ) :
    τ * γ u a b τ t i x ≤ τ + excess u a b τ t i x := by
  have h := mul_le_mul_of_nonneg_right (m_lo u a b τ t) (γ_pos u a b ht t i x).le
  have hp := m_pos u a b ht t
  unfold γ excess at *
  split_ifs at h ⊢
  · rw [mul_div_cancel₀ _ hp.ne'] at h
    linarith
  · rw [mul_div_cancel₀ _ hp.ne'] at h
    linarith
  · simp

theorem cancel_S (hab : a ≠ b) (u : Plane → ℝ) (U : Plane → ℂ)
    (ht : 0 < τ) (t : Path V q) (z : Plane) :
    (m u a b τ t * γ u a b τ t a z.1 * γ u a b τ t b z.2) • S u U a b τ t z = U z := by
  have h := m_pos u a b ht t
  have ha := W_pos u b ht t z.1
  have hb := W_pos (u ∘ Prod.swap) a ht t z.2
  simp only [γ, ite_true, hab.symm, ite_false, S, smul_smul]
  convert one_smul ℝ (U z) using 2
  field_simp

theorem cancel_norm (hab : a ≠ b) {U : Plane → ℂ} (hU : ∀ z, ‖U z‖ = u z)
    (ht : 0 < τ) (t : Path V q) (z : Plane) :
    m u a b τ t * γ u a b τ t a z.1 * γ u a b τ t b z.2 * ‖S u U a b τ t z‖ = u z := by
  have h := congrArg norm (cancel_S hab u U ht t z)
  rwa [norm_smul, hU, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (m_pos _ _ _ ht t).le
    (γ_pos _ _ _ ht t _ _).le) (γ_pos _ _ _ ht t _ _).le)] at h

theorem schur_row (hab : a ≠ b) {U : Plane → ℂ} (hU : ∀ z, ‖U z‖ = u z)
    (ht : 0 < τ) (t : Path V q) (x : ℝ) :
    (∫ y, ‖S u U a b τ t (x,y)‖ * γ u a b τ t b y ∂I b t) ≤ 1 := by
  have h (y : ℝ) : ‖S u U a b τ t (x,y)‖ * γ u a b τ t b y = u (x,y) / W u b τ t x := by
    have hm := m_pos u a b ht t
    have ha := W_pos u b ht t x
    have hb := W_pos (u ∘ Prod.swap) a ht t y
    simp only [norm_S hU ht, γ, ite_true, hab.symm, ite_false]
    field_simp
  simp_rw [h]
  rw [integral_div]
  exact (div_le_one (W_pos _ _ ht t _)).mpr (W_dom _ _ _ t _)

theorem schur_col {U : Plane → ℂ} (hU : ∀ z, ‖U z‖ = u z)
    (ht : 0 < τ) (t : Path V q) (y : ℝ) :
    (∫ x, ‖S u U a b τ t (x,y)‖ * γ u a b τ t a x ∂I a t) ≤ 1 := by
  have h (x : ℝ) : ‖S u U a b τ t (x,y)‖ * γ u a b τ t a x =
      u (x,y) / W (u ∘ Prod.swap) a τ t y := by
    have hm := m_pos u a b ht t
    have ha := W_pos u b ht t x
    have hb := W_pos (u ∘ Prod.swap) a ht t y
    simp only [norm_S hU ht, γ, ite_true]
    field_simp
  simp_rw [h]
  rw [integral_div]
  exact (div_le_one (W_pos _ _ ht t _)).mpr (W_dom (u ∘ Prod.swap) _ _ t _)

end Entangled.Maximal
