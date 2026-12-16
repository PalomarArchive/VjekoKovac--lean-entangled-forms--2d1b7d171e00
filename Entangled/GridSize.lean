module

public import Entangled.GridBudget

/-!
# Hilbert–Schmidt size on the finite alphabet

Bounds for matrices on the changed grid are uniform in the generation.
An entry may depend on both digits, the two grid labels, and the path.
Only the support in the last two grid labels must be fixed across paths.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open MeasureTheory Set Real

variable {V E : Type} {q m : ℕ} [Fintype E]
    (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) {τ : ℝ}

/-- Squared Hilbert–Schmidt norm in the new marginals. -/
def hsSquared (τ : ℝ) (t : Path V q) (i j : V)
    (F : (Fin q × Fin (m+1)) × (Fin q × Fin (m+1)) → ℂ) :=
  ∑ x, ∑ y, μ G e U τ t i x * μ G e U τ t j y * ‖F (x,y)‖^2

variable [DecidableEq V]

def density (τ : ℝ) (t : Path V q) (i : V) (x : Fin (m+1)) : ℝ :=
  Maximal.γ (kernel U e) (G.left e) (G.right e) τ t i (leftPoint m x)

theorem density_label (τ : ℝ) (t : Path V q) (i : V) (x : ℝ) :
    density G e U τ t i (tag m x) =
      Maximal.γ (kernel U e) (G.left e) (G.right e) τ t i x := by
  unfold density Maximal.γ
  split_ifs
  · simp only [W_label (kernel_left e U)]
  · simp only [W_label (kernel_right e U)]
  · rfl

theorem μ_density (τ : ℝ) (t : Path V q) (i : V) (x : Fin q × Fin (m+1)) :
    μ G e U τ t i x = ν m t i x * density G e U τ t i x.2 := by
  unfold μ density Maximal.γ
  by_cases hi : i = G.left e
  · subst i
    rw [Atom.reweight_left, ite_eq_left rfl, mul_div_assoc]
    rfl
  by_cases hj : i = G.right e
  · subst i
    rw [Atom.reweight_right, ite_eq_right hi, ite_eq_left rfl, mul_div_assoc]
    rfl
  rw [Atom.reweight_other _ _ _ _ _ _ hi hj, ite_eq_right hi, ite_eq_right hj, mul_one]

theorem hs_labels (hq : 2 ≤ q) (ht : 0 < τ) (hs : τ ≤ 1) (hU : ∀ z, ‖U e z‖ ≤ 1)
    (t : Path V q) (i j : V) (F : Fin (m+1) × Fin (m+1) → ℂ) (hb : ∀ z, ‖F z‖ ≤ 1) :
    hsSquared G e U τ t i j (fun z => F (z.1.2,z.2.2)) =
      Maximal.hsSquared (kernel U e) (G.left e) (G.right e) τ t i j (F ∘ project m) := by
  let f (x y : Fin (m+1)) :=
    density G e U τ t i x * density G e U τ t j y * ‖F (x,y)‖^2
  have he (x : Fin q × Fin (m+1)) :
      (∑ y, μ G e U τ t i x * μ G e U τ t j y * ‖F (x.2, y.2)‖^2) =
        ν m t i x * (∫ y, f x.2 (tag m y) ∂Maximal.I j t) := by
    rw [← ν_integral hq m t j (f x.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [μ_density, μ_density]
    unfold f
    ring
  unfold hsSquared Maximal.hsSquared
  simp_rw [he]
  have := Maximal.prob hq i t
  have := Maximal.prob hq j t
  rw [ν_integral hq m t i (fun x => ∫ y, f x (tag m y) ∂Maximal.I j t)]
  rw [integral_prod _ (Maximal.hs_int hq (kernel_unit e U hU) ht hs (G.left e) (G.right e)
    t i j ((measurable_of_countable F).comp (project_measurable m)) (fun z => hb _))]
  simp only [f, density_label]
  rfl

omit [DecidableEq V] in
theorem hs_majorize (ht : 0 < τ) (t : Path V q) (i j : V)
    (F : (Fin q × Fin (m+1)) × (Fin q × Fin (m+1)) → ℂ) (hb : ∀ z, ‖F z‖ ≤ 1)
    {T : Finset (Fin (m+1) × Fin (m+1))} (hz : ∀ z, (z.1.2,z.2.2) ∉ T → F z = 0) :
    hsSquared G e U τ t i j F ≤
      hsSquared G e U τ t i j (fun z => if (z.1.2,z.2.2) ∈ T then 1 else 0) := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (μ_nonneg G e U ht t i x) (μ_nonneg G e U ht t j y))
  by_cases h : (x.2,y.2) ∈ T
  · simpa only [h, ite_true, norm_one, one_pow] using pow_le_one₀ (norm_nonneg _) (hb (x,y)) (n := 2)
  · simp [h, hz (x,y) h]

omit [DecidableEq V] in
theorem area_fibre (T : Finset (Fin (m+1) × Fin (m+1))) :
    square.real (project m ⁻¹' (T : Set (Fin (m+1) × Fin (m+1)))) =
      T.card * (((m:ℝ)+1)⁻¹ ^ 2) := by
  have := cell_probability 0 zero_lt_one
  have : IsProbabilityMeasure square := by unfold square; infer_instance
  have h : (square.map (project m)).real T =
      square.real (project m ⁻¹' (T : Set (Fin (m+1) × Fin (m+1)))) := by
    rw [measureReal_def, Measure.map_apply (project_measurable _) T.measurableSet]
    rfl
  rw [← h]
  have he : (T : Set (Fin (m+1) × Fin (m+1))) = ⋃ a ∈ T, ({a} : Set _) := by ext; simp
  rw [he, measureReal_biUnion_finset (fun _ _ _ _ hn => Set.disjoint_singleton.mpr hn)
      (fun _ _ => measurableSet_singleton _)]
  simp [project_mass]

variable [Fintype V] {p : Path V q → Digit V q → ℝ} {i j : V}

/-- Each term is an actual finite double sum on the alphabet. The
distinguished and tested edges may overlap arbitrarily. -/
theorem hs_level (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (ht : 0 < τ) (hs : τ ≤ 1/2) (hU : ∀ z, ‖U e z‖ ≤ 1)
    {R : Finset (Fin (m+1) × Fin (m+1))} (hR : ∀ z, z ∉ R → U e z = 0)
    (n : ℕ) (F : Path V q → (Fin q × Fin (m+1)) × (Fin q × Fin (m+1)) → ℂ)
    (hb : ∀ t z, ‖F t z‖ ≤ 1) {T : Finset (Fin (m+1) × Fin (m+1))}
    (hz : ∀ t z, (z.1.2,z.2.2) ∉ T → F t z = 0) :
    level p n [] (fun t => normalizer G e U τ t * hsSquared G e U τ t i j (F t)) ≤
      16 * log (2 / τ)^2 * (R.card * (((m:ℝ)+1)⁻¹ ^ 2)) + τ * (T.card * (((m:ℝ)+1)⁻¹ ^ 2)) := by
  let f (z : Fin (m+1) × Fin (m+1)) := if z ∈ T then (1:ℂ) else 0
  have hf (z) : ‖f z‖ ≤ 1 := by unfold f; split <;> simp
  have hfm : Measurable (f ∘ project m) :=
    (measurable_of_countable f).comp (project_measurable m)
  have hT := (project_measurable m) T.measurableSet
  have h := Maximal.hs_level hq hp (show Joined G (G.left e) (G.right e) from ⟨e,rfl⟩) hij
    (kernel_unit e U hU) ht hs n (fun _ => f ∘ project m) (fun _ => hfm) (fun _ _ => hf _)
    hT (fun _ _ hx => ite_eq_right hx)
  rw [area_fibre] at h
  apply le_trans _ (h.trans (add_le_add (mul_le_mul_of_nonneg_left (kernel_support e U hU hR)
    (by positivity)) le_rfl))
  refine level_mono hp.nonneg n [] fun t _ => ?_
  rw [← hs_labels G e U hq ht (show τ ≤ 1 by linarith) hU t i j f hf]
  exact mul_le_mul_of_nonneg_left (hs_majorize G e U ht t i j (F t) (hb t) (hz t))
    (normalizer_pos G e U ht t).le

end Entangled.Grid
