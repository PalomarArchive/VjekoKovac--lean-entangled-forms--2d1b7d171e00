module

public import Entangled.MaximalSchur

/-!
# Size at an arbitrary generation, including the leaves

For any edge and any kernel bounded by one on a fixed support, its squared
Hilbert–Schmidt norm in the new densities, multiplied by m, is bounded by
the budget plus τ times the *original* projected area of its support.
The kernel itself may vary with the path. This includes the case S/K.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real

variable {V E : Type} {q : ℕ} {u : Plane → ℝ} {τ : ℝ} {a b i j : V}

private theorem scalar_size {r x y f e g : ℝ} (hr : τ ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f) (hf' : f ≤ 1) (he : 0 ≤ e)
    (hg : 0 ≤ g) (he' : τ*x ≤ τ + e) (hg' : τ*y ≤ τ + g) :
    r * (x * y * f) ≤ (r - τ) * (x * y) + τ * f + e * y + g := by
  have ha := mul_le_mul_of_nonneg_left hf' (mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hx hy))
  have hb := mul_le_mul_of_nonneg_right he' (mul_nonneg hy hf)
  have hc := mul_le_mul_of_nonneg_right hg' hf
  have hd := mul_le_mul_of_nonneg_left hf' (mul_nonneg he hy)
  have hi := mul_le_mul_of_nonneg_left hf' hg
  linarith only [ha,hb,hc,hd,hi]

theorem square_bound {F : Plane → ℂ} (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    UnitBound (fun z => ‖F z‖^2) := by
  refine ⟨hF.norm.pow_const 2, fun _ => sq_nonneg _, fun z => ?_⟩
  exact pow_le_one₀ (norm_nonneg _) (hb _)

variable [DecidableEq V]

/-- Squared Hilbert–Schmidt norm, written against the original product law. -/
def hsSquared (u : Plane → ℝ) (a b : V) (τ : ℝ) (t : Path V q) (i j : V)
    (F : Plane → ℂ) : ℝ :=
  ∫ z : Plane, γ u a b τ t i z.1 * γ u a b τ t j z.2 * ‖F z‖^2 ∂(I i t).prod (I j t)

theorem hs_int (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (i j : V) {F : Plane → ℂ}
    (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    Integrable (fun z : Plane => γ u a b τ t i z.1 * γ u a b τ t j z.2 * ‖F z‖^2)
      ((I i t).prod (I j t)) := by
  have h := (γ_int hq hu ht hs a b t i).mul_prod (γ_int hq hu ht hs a b t j)
  have h' := square_bound hF hb
  refine h.mono' (h.1.mul h'.meas.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
  have hp := mul_nonneg (γ_pos u a b ht t i z.1).le (γ_pos u a b ht t j z.2).le
  rw [Real.norm_of_nonneg (mul_nonneg hp (h'.lo _))]
  exact mul_le_of_le_one_right hp (h'.hi _)

theorem excess_mean (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (i : V) :
    (∫ x, excess u a b τ t i x ∂I i t) =
      (if i = a then J u a b τ t else if i = b then J (u ∘ Prod.swap) b a τ t else 0) := by
  have := prob hq i t
  unfold excess
  split_ifs with ha hb
  · subst i
    rw [integral_sub (W_int hq hu ht hs a b t t) (integrable_const _)]
    simp [J]
  · subst i
    rw [integral_sub (W_int hq hu.swap ht hs b a t t) (integrable_const _)]
    simp [J]
  · simp

theorem excess_pair (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (hij : i ≠ j) :
    (∫ x, excess u a b τ t i x ∂I i t) + (∫ y, excess u a b τ t j y ∂I j t) ≤ A u a b τ t := by
  have h₁ := J_nonneg hq hu ht hs a b t
  have h₂ := J_nonneg hq hu.swap ht hs b a t
  rw [excess_mean hq hu ht hs, excess_mean hq hu ht hs, A]
  split_ifs <;> first | solve_by_elim | linarith | grind

/-- Local weighted Hilbert–Schmidt estimate in Section 4. -/
theorem hs_local (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (hij : i ≠ j) {F : Plane → ℂ}
    (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    m u a b τ t * hsSquared u a b τ t i j F ≤
      budget u a b τ t + τ * ∫ z, ‖F z‖^2 ∂(I i t).prod (I j t) := by
  have := prob hq i t
  have := prob hq j t
  let μ := (I i t).prod (I j t)
  let x := γ u a b τ t i
  let y := γ u a b τ t j
  let e := excess u a b τ t i
  let g := excess u a b τ t j
  let r := m u a b τ t
  have hx := γ_int hq hu ht hs a b t i
  have hy := γ_int hq hu ht hs a b t j
  have he := excess_int hq hu ht hs a b t i
  have hg := excess_int hq hu ht hs a b t j
  have hu' := square_bound hF hb
  have hr : 0 ≤ r - τ := sub_nonneg.mpr (m_lo _ _ _ _ _)
  have h₁ : Integrable (fun z : Plane => (r - τ) * (x z.1 * y z.2)) μ :=
    (hx.mul_prod hy).const_mul _
  have h₂ : Integrable (fun z : Plane => τ * ‖F z‖^2) μ := (hu'.integrable μ).const_mul _
  have h₃ : Integrable (fun z : Plane => e z.1 * y z.2) μ := he.mul_prod hy
  have h₄ : Integrable (fun z : Plane => g z.2) μ := hg.comp_snd _
  calc
    _ ≤ ∫ z : Plane, (r - τ) * (x z.1 * y z.2) + τ * ‖F z‖^2 + e z.1 * y z.2 + g z.2 ∂μ := by
      rw [hsSquared, ← integral_const_mul]
      exact integral_mono ((hs_int hq hu ht hs a b t i j hF hb).const_mul _)
        (((h₁.add h₂).add h₃).add h₄) fun z =>
          scalar_size (m_lo _ _ _ _ _) (γ_pos _ _ _ ht t _ _).le (γ_pos _ _ _ ht t _ _).le
            (hu'.lo _) (hu'.hi _) (excess_nonneg _ _ _ _ _ _ _) (excess_nonneg _ _ _ _ _ _ _)
            (γ_cutoff _ _ _ ht t _ _) (γ_cutoff _ _ _ ht t _ _)
    _ = (r - τ) * ((∫ v, x v ∂I i t) * (∫ w, y w ∂I j t)) +
        τ * (∫ z, ‖F z‖^2 ∂μ) + (∫ v, e v ∂I i t) * (∫ w, y w ∂I j t) +
        ∫ w, g w ∂I j t := by
      rw [integral_add ((h₁.fun_add h₂).fun_add h₃) h₄, integral_add (h₁.fun_add h₂) h₃, integral_add h₁ h₂,
        integral_const_mul, integral_const_mul]
      simp only [μ, integral_prod_mul, integral_fun_snd, probReal_univ, one_smul]
    _ ≤ _ := by
      have hy' : (∫ w, y w ∂I j t) ≤ 1 := γ_mass hq u a b ht t j
      have hxy : (∫ v, x v ∂I i t) * (∫ w, y w ∂I j t) ≤ 1 :=
        (mul_le_of_le_one_right (integral_nonneg (fun z => (γ_pos u a b ht t i z).le)) hy').trans
          (γ_mass hq u a b ht t i)
      have he' : (∫ v, e v ∂I i t) * (∫ w, y w ∂I j t) ≤ ∫ v, e v ∂I i t :=
        mul_le_of_le_one_right (integral_nonneg (excess_nonneg u a b τ t i)) hy'
      have hpair : (∫ v, e v ∂I i t) + (∫ w, g w ∂I j t) ≤ A u a b τ t :=
        excess_pair hq hu ht hs a b t hij
      change _ ≤ (r - τ + A u a b τ t) + τ * ∫ z, ‖F z‖^2 ∂μ
      linarith only [mul_le_of_le_one_right hr hxy, he', hpair]

variable [Fintype V] [Fintype E] {G : Graph V E} {p : Path V q → Digit V q → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem joined_ne (hij : Joined G i j) : i ≠ j := by
  obtain ⟨e,he⟩ := hij
  rintro rfl
  have ha : G.left e ∈ ({i,i} : Set V) := by rw [he]; simp
  have hb : G.right e ∈ ({i,i} : Set V) := by rw [he]; simp
  simp at ha hb
  exact G.distinct e (ha.trans hb.symm)

/-- Project the original support using only the two-coordinate law. -/
theorem square_size (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j) (n : ℕ)
    (F : Path V q → Plane → ℂ) (hF : ∀ t, Measurable (F t)) (hb : ∀ t z, ‖F t z‖ ≤ 1)
    {T : Set Plane} (hT : MeasurableSet T) (hz : ∀ t z, z ∉ T → F t z = 0) :
    level p n [] (fun t => ∫ z, ‖F t z‖^2 ∂(I i t).prod (I j t)) ≤ square.real T := by
  let v := T.indicator (fun _ => (1:ℝ))
  have hv : UnitBound v := by
    refine ⟨measurable_const.indicator hT, fun z => ?_, fun z => ?_⟩ <;>
      by_cases h : z ∈ T <;> simp [v, h]
  have hi (s : Path V q) : Integrable v ((I i s).prod (I j s)) := by
    have := prob hq i s
    have := prob hq j s
    exact hv.integrable _
  let f (t : Path V q) := ∫ z, v z ∂(I i t).prod (I j t)
  calc
    _ ≤ level p n [] f := by
      refine level_mono hp.nonneg n [] fun t _ => ?_
      have := prob hq i t
      have := prob hq j t
      have hu' := square_bound (hF t) (hb t)
      refine integral_mono (hu'.integrable _) (hi t) fun z => ?_
      by_cases hz' : z ∈ T
      · simpa only [v, Set.indicator_of_mem hz'] using hu'.hi z
      · simp [v, hz', hz t z hz']
    _ ≤ f [] := expect_le_initial _ hp.nonneg _ (fun t => (conditional_pair hq hp hij t v hi).le) n
    _ ≤ _ := integral_support hT hv (fun z hz' => Set.indicator_of_notMem hz' _)

/-- Leaf (or intermediate generation) estimate for *any* edge, even if it
shares one or both vertices with the distinguished edge. -/
theorem hs_level (hq : 2 ≤ q) (hp : Law G p) (hab : Joined G a b) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1/2) (n : ℕ)
    (F : Path V q → Plane → ℂ) (hF : ∀ t, Measurable (F t)) (hb : ∀ t z, ‖F t z‖ ≤ 1)
    {T : Set Plane} (hT : MeasurableSet T) (hz : ∀ t z, z ∉ T → F t z = 0) :
    level p n [] (fun t => m u a b τ t * hsSquared u a b τ t i j (F t)) ≤
      16 * log (2 / τ)^2 * (∫ z, u z ∂square) + τ * square.real T := by
  have hs' : τ ≤ 1 := by linarith
  calc
    _ ≤ level p n [] (fun t => budget u a b τ t + τ * ∫ z, ‖F t z‖^2 ∂(I i t).prod (I j t)) :=
      level_mono hp.nonneg n [] fun t _ => hs_local hq hu ht hs' a b t (joined_ne hij) (hF t) (hb t)
    _ ≤ _ := by
      rw [level_add, level_mul]
      exact add_le_add (budget_bound hq hp hab hu ht hs n)
        (mul_le_mul_of_nonneg_left (square_size hq hp hij n F hF hb hT hz) ht.le)

/-- With τ = n₀/(2n*) the preceding result has the advertised n₀H² scale. -/
theorem hs_restricted (hq : 2 ≤ q) (hp : Law G p) (hab : Joined G a b) (hij : Joined G i j)
    {U : Plane → ℂ} (hU : Measurable U) (hu : ∀ z, ‖U z‖ ≤ 1)
    {R : Set Plane} (hR : MeasurableSet R) (huz : ∀ z, z ∉ R → U z = 0)
    {nMax : ℝ} (hlo : 0 < square.real R) (hhi : square.real R ≤ nMax)
    (hτ : τ = square.real R / (2 * nMax)) (n : ℕ)
    (F : Path V q → Plane → ℂ) (hF : ∀ t, Measurable (F t)) (hb : ∀ t z, ‖F t z‖ ≤ 1)
    {T : Set Plane} (hT : MeasurableSet T) (hz : ∀ t z, z ∉ T → F t z = 0)
    (hmax : square.real T ≤ nMax) :
    level p n [] (fun t => m (fun z => ‖U z‖) a b τ t *
      hsSquared (fun z => ‖U z‖) a b τ t i j (F t)) ≤
      17 * log (2 / τ)^2 * square.real R := by
  have hm := hlo.trans_le hhi
  have ht : 0 < τ := by rw [hτ]; positivity
  have hs : τ ≤ 1/2 := by rw [hτ, div_le_iff₀ (by positivity)]; linarith
  have hh := H_ge_one ht hs
  have h₀ : (∫ z, ‖U z‖ ∂square) ≤ square.real R :=
    integral_support hR (unit_norm hU hu) (fun z h => by simp [huz z h])
  have h₁ : τ * square.real T ≤ square.real R / 2 := by
    refine (mul_le_mul_of_nonneg_left hmax ht.le).trans_eq ?_
    rw [hτ]
    field_simp
  apply (hs_level hq hp hab hij (unit_norm hU hu) ht hs n F hF hb hT hz).trans
  have h₂ : 1 ≤ log (2 / τ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (log (2 / τ))),
    mul_le_mul_of_nonneg_right h₂ hlo.le, h₁, hlo]

end Entangled.Maximal
