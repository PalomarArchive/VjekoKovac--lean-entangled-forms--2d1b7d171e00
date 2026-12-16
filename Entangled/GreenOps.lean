module

public import Entangled.Green
public import Entangled.Continuous
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section

/-!
# Smoothing in a selected coordinate

The operators below act on the translated and dilated edge input, with
all vertex variables present. Independence of a second coordinate is
preserved. We also split off one coordinate of product Lebesgue measure
to justify cancellation with arbitrary bounded measurable multipliers.
-/

noncomputable section
namespace Entangled.Green
open MeasureTheory Set SchwartzMap Exponential
open scoped ENNReal LineDeriv

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Input (V : Type) := (V → ℝ) → ℂ

def dir (i : V) : V → ℝ := Pi.single i 1

def Good (A : Input V) := Measurable A ∧ ∃ M : ℝ, ∀ v, ‖A v‖ ≤ M
def Free (i : V) (A : Input V) := ∀ v : V → ℝ, ∀ s : ℝ, A (v + s • dir i) = A v

def op (K : ℝ → ℝ) (i : V) (A : Input V) (v : V → ℝ) : ℂ :=
  ∫ s : ℝ, A (v + s • dir i) * (K s : ℂ)

def baseValue (i : V) (A : Input V) (v : V → ℝ) : ℂ :=
  op P i A (Function.update v i 0)

def diff (i : V) (A : Input V) (v : V → ℝ) : ℂ :=
  op P i A v - baseValue i A v

variable {A B : Input V} {i j : V}

omit [Fintype V] [DecidableEq V] in
theorem Good.mul (ha : Good A) (hb : Good B) : Good (fun v => A v * B v) := by
  obtain ⟨hm, M, h⟩ := ha
  obtain ⟨hn, N, k⟩ := hb
  refine ⟨hm.mul hn, M*N, fun v => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h v) (k v) (norm_nonneg _) ((norm_nonneg _).trans (h v))

omit [Fintype V] [DecidableEq V] in
theorem Good.sub (ha : Good A) (hb : Good B) : Good (fun v => A v - B v) := by
  obtain ⟨hm, M, h⟩ := ha
  obtain ⟨hn, N, k⟩ := hb
  exact ⟨hm.sub hn, M+N, fun v => (norm_sub_le _ _).trans (add_le_add (h v) (k v))⟩

omit [DecidableEq V] in
theorem Good.integrable (ha : Good A) (k : 𝓢(V → ℝ, ℂ)) :
    Integrable (fun v => A v * k v) := by
  obtain ⟨hm, M, h⟩ := ha
  exact k.integrable.bdd_mul hm.aestronglyMeasurable (ae_of_all _ h)

omit [Fintype V] in
theorem Good.op {K : ℝ → ℝ} (ha : Good A) (hm : Measurable K)
    (hi : Integrable (fun s => (K s : ℂ))) (i : V) : Good (Green.op K i A) := by
  obtain ⟨hn, M, h⟩ := ha
  constructor
  · have hh : Measurable (fun u : (V → ℝ) × ℝ => A (u.1 + u.2 • dir i) * (K u.2 : ℂ)) := by
      exact (hn.comp (by fun_prop : Measurable (fun u : (V → ℝ) × ℝ => u.1 + u.2 • dir i))).mul (Complex.measurable_ofReal.comp (hm.comp measurable_snd))
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  · refine ⟨∫ s, M * ‖(K s : ℂ)‖, fun v => ?_⟩
    exact norm_integral_le_of_norm_le (hi.norm.const_mul M) (ae_of_all _ fun s => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

omit [Fintype V] in
theorem Good.smooth (ha : Good A) (i : V) : Good (Green.op P i A) :=
  ha.op (by unfold P; fun_prop) integrable_P i

omit [Fintype V] in
theorem Good.wave (ha : Good A) (i : V) : Good (Green.op W i A) :=
  ha.op measurable_W integrable_W_complex i

omit [Fintype V] in
theorem Good.base (ha : Good A) (i : V) : Good (baseValue i A) := by
  obtain ⟨hm, M, h⟩ := ha.smooth i
  exact ⟨hm.comp (by fun_prop : Measurable (fun v : V → ℝ => Function.update v i 0)),
    M, fun v => h _⟩

omit [Fintype V] in
theorem Good.diff (ha : Good A) (i : V) : Good (Green.diff i A) :=
  (ha.smooth i).sub (ha.base i)

omit [Fintype V] in
theorem replace (i : V) (v : V → ℝ) (t : ℝ) :
    Function.update v i t = v + (t - v i) • dir i := by
  funext j
  by_cases h : j = i
  · subst j; simp [dir]
  · simp [Function.update_of_ne h, dir, Pi.single_eq_of_ne h]

omit [Fintype V] in
theorem Free.op (hb : Free j B) (K : ℝ → ℝ) (i : V) : Free j (Green.op K i B) := by
  intro v t
  unfold Green.op
  simp_rw [add_right_comm v (t • dir j), hb _ t]

omit [Fintype V] in
theorem Free.sub (ha : Free j A) (hb : Free j B) : Free j (fun v => A v - B v) :=
  fun v t => by simp only [ha v t, hb v t]

omit [Fintype V] in
theorem Free.mul (ha : Free j A) (hb : Free j B) : Free j (fun v => A v * B v) :=
  fun v t => by simp only [ha v t, hb v t]

omit [Fintype V] in
theorem Free.base (ha : Free j A) (h : i ≠ j) : Free j (baseValue i A) := by
  intro v t
  have he : Function.update (v + t • dir j) i 0 = Function.update v i 0 + t • dir j := by
    rw [replace, replace, add_right_comm v (t • dir j)]
    simp [dir, Pi.single_eq_of_ne h]
  rw [baseValue, he, ha.op P i, baseValue]

omit [Fintype V] in
theorem Free.diff (ha : Free j A) (h : i ≠ j) : Free j (Green.diff i A) :=
  (ha.op P i).sub (ha.base h)

omit [Fintype V] in
theorem free_base (i : V) (A : Input V) : Free i (baseValue i A) := by
  intro v t
  have he : Function.update (v + t • dir i) i 0 = Function.update v i 0 := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h, dir, Pi.single_eq_of_ne h]
  rw [baseValue, he, baseValue]

private def join (i : V) : (({j : V // j ≠ i} → ℝ) × ℝ) ≃ᵐ (V → ℝ) where
  toFun x j := if h : j = i then x.2 else x.1 ⟨j,h⟩
  invFun v := (fun j => v j.val, v i)
  left_inv := by
    intro x
    ext j
    · simp [j.property]
    · simp
  right_inv := by intro v; ext j; by_cases h : j = i <;> simp [h]
  measurable_toFun := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i <;> simp [h] <;> fun_prop
  measurable_invFun := by
    change Measurable (fun v : V → ℝ => (fun j : {j : V // j ≠ i} => v j.val, v i))
    fun_prop

private theorem join_preserving (i : V) :
    MeasurePreserving (join i) (volume.prod volume) volume := by
  refine ⟨(join i).measurable, (Measure.pi_eq (μ := fun _ : V => (volume : Measure ℝ))
    (μ' := Measure.map (join i) (volume.prod volume)) ?_).symm⟩
  intro s _
  have hs : join i ⁻¹' (univ.pi s) =
      (univ.pi (fun j : {j : V // j ≠ i} => s j.val)) ×ˢ s i := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_prod, join, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨fun j => by simpa [j.property] using h j.val, by simpa using h i⟩
    · rintro ⟨h, hx⟩ j
      split
      · next hj => subst j; exact hx
      · next hj => exact h ⟨j,hj⟩
  rw [MeasurableEquiv.map_apply, hs, Measure.prod_prod, volume_pi_pi,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => volume (s j)) i, mul_comm]

theorem cancel (ha : Good A) (hi : Free i A) (k : 𝓢(V → ℝ, ℂ))
    (hk : ∀ v, (∫ t : ℝ, k (Function.update v i t)) = 0) :
    (∫ v, A v * k v) = 0 := by
  have hp := join_preserving i
  rw [← hp.integral_comp' (fun v => A v * k v),
    integral_prod (fun x => A (join i x) * k (join i x)) (hp.integrable_comp_of_integrable (ha.integrable k))]
  have he (x : {j : V // j ≠ i} → ℝ) (t : ℝ) :
      join i (x,t) = Function.update (join i (x,0)) i t := by
    ext j
    by_cases h : j = i <;> simp [join, h]
  have hA (v : V → ℝ) (t : ℝ) : A (Function.update v i t) = A v := by
    rw [replace, hi]
  have heq (x : {j : V // j ≠ i} → ℝ) :
      (∫ t, A (join i (x,t)) * k (join i (x,t))) = 0 := by
    calc
      _ = ∫ t : ℝ, A (join i (x,0)) * k (Function.update (join i (x,0)) i t) := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by dsimp only; rw [he x t, hA]
      _ = 0 := by rw [integral_const_mul, hk, mul_zero]
  simp_rw [heq, integral_zero]

end Entangled.Green
