module

public import Entangled.GridWeights

/-!
# Schur and mass bounds for the reweighted finite grid

The marginal bounds are proved by pushing the actual cell measure to
the finite labels, including those whose current mass vanishes.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open MeasureTheory Set

variable {V E : Type} {q m : ℕ}

theorem leftPoint_tag (m : ℕ) (b : Fin (m+1)) : tag m (leftPoint m b) = b := by
  have h : leftPoint m b ∈ Ico (0:ℝ) 1 := by
    refine ⟨by unfold leftPoint; positivity, (div_lt_one (by positivity : 0 < (m:ℝ)+1)).mpr ?_⟩
    exact_mod_cast b.isLt
  rw [tag_eq_iff m h b]
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- Only the label is needed for an unmodulated integrand. -/
theorem ν_integral (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) (f : Fin (m+1) → ℝ) :
    (∑ x, ν m t i x * f x.2) = ∫ y, f (tag m y) ∂Maximal.I i t := by
  rw [Fintype.sum_prod_type_right]
  simp only [← Finset.sum_mul, ν_label hq]
  have := Maximal.prob hq i t
  have hi : Integrable f ((Maximal.I i t).map (tag m)) := Integrable.of_finite
  rw [← integral_map (tag_measurable m).aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype hi]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [measureReal_def, Measure.map_apply (tag_measurable m) (measurableSet_singleton b)]
  rfl

theorem W_label {v : Plane → ℝ}
    (hv : ∀ x x', tag m x = tag m x' → ∀ y, v (x,y) = v (x',y))
    (j : V) (τ : ℝ) (t : Path V q) (x : ℝ) :
    Maximal.W v j τ t (leftPoint m (tag m x)) = Maximal.W v j τ t x := by
  have hrow (s : Path V q) :
      Maximal.row v j s (leftPoint m (tag m x)) = Maximal.row v j s x := by
    unfold Maximal.row
    exact integral_congr_ae (Filter.Eventually.of_forall (hv _ _ (leftPoint_tag _ _)))
  induction t with
  | nil => rw [Maximal.W, Maximal.W, hrow]
  | cons d t ih => rw [Maximal.W, Maximal.W, ih, hrow]

theorem W_integral (hq : 2 ≤ q) {v : Plane → ℝ}
    (hv : ∀ x x', tag m x = tag m x' → ∀ y, v (x,y) = v (x',y))
    (i j : V) (τ : ℝ) (s t : Path V q) :
    (∑ x, ν m t i x * Maximal.W v j τ s (leftPoint m x.2)) =
      ∫ y, Maximal.W v j τ s y ∂Maximal.I i t := by
  rw [ν_integral hq m t i (fun b => Maximal.W v j τ s (leftPoint m b))]
  exact integral_congr_ae (Filter.Eventually.of_forall (W_label hv j τ s))

variable [Fintype E] (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) {τ : ℝ}

omit [Fintype E] in
theorem kernel_left (x x' : ℝ) (h : tag m x = tag m x') (y : ℝ) :
    kernel U e (x,y) = kernel U e (x',y) := by simp [kernel, project, h]

omit [Fintype E] in
theorem kernel_right (x x' : ℝ) (h : tag m x = tag m x') (y : ℝ) :
    (kernel U e ∘ Prod.swap) (x,y) = (kernel U e ∘ Prod.swap) (x',y) := by
  simp [kernel, project, h]

omit [Fintype E] in
theorem kernel_unit (hU : ∀ z, ‖U e z‖ ≤ 1) : Maximal.UnitBound (kernel U e) :=
  Maximal.unit_norm ((measurable_of_countable (U e)).comp (project_measurable m))
    (fun z => hU (project m z))

theorem wa_mean (hq : 2 ≤ q) (τ : ℝ) (t : Path V q) :
    (∑ x, ν m t (G.left e) x * wa G e U τ t x) ≤ normalizer G e U τ t := by
  unfold wa
  rw [W_integral hq (kernel_left e U)]
  exact Maximal.W_mean_le_m _ _ _ _ _

theorem wb_mean (hq : 2 ≤ q) (τ : ℝ) (t : Path V q) :
    (∑ x, ν m t (G.right e) x * wb G e U τ t x) ≤ normalizer G e U τ t := by
  unfold wb
  rw [W_integral hq (kernel_right e U)]
  exact Maximal.W_swap_mean_le_m _ _ _ _ _

theorem μ_sum (hq : 2 ≤ q) (ht : 0 < τ) (t : Path V q) (i : V) :
    (∑ x, μ G e U τ t i x) ≤ 1 :=
  Atom.mass_reweight G e _ _ _ _ (normalizer_pos G e U ht t)
    (fun i => (ν_sum hq m t i).le) (by simpa only [one_mul] using wa_mean G e U hq τ t)
      (by simpa only [one_mul] using wb_mean G e U hq τ t) i

theorem wa_row (hq : 2 ≤ q) (τ : ℝ) (t : Path V q) (x : Fin q × Fin (m+1)) :
    (∑ y, ‖input q U e (x,y)‖ * ν m t (G.right e) y) ≤ wa G e U τ t x := by
  simp_rw [mul_comm _ (ν _ _ _ _)]
  rw [show (∑ y, ν m t (G.right e) y * ‖input q U e (x,y)‖) =
    (∫ y, ‖U e (x.2,tag m y)‖ ∂Maximal.I (G.right e) t) from
    ν_integral hq m t _ (fun b => ‖U e (x.2,b)‖)]
  have h := Maximal.W_dom (kernel U e) (G.right e) τ t (leftPoint m x.2)
  simpa only [Maximal.row, kernel, project, leftPoint_tag, wa] using h

theorem wb_col (hq : 2 ≤ q) (τ : ℝ) (t : Path V q) (y : Fin q × Fin (m+1)) :
    (∑ x, ‖input q U e (x,y)‖ * ν m t (G.left e) x) ≤ wb G e U τ t y := by
  simp_rw [mul_comm _ (ν _ _ _ _)]
  rw [show (∑ x, ν m t (G.left e) x * ‖input q U e (x,y)‖) =
    (∫ x, ‖U e (tag m x,y.2)‖ ∂Maximal.I (G.left e) t) from
    ν_integral hq m t _ (fun b => ‖U e (b,y.2)‖)]
  have h := Maximal.W_dom (kernel U e ∘ Prod.swap) (G.left e) τ t (leftPoint m y.2)
  simpa only [Maximal.row, Function.comp_apply, Prod.swap_prod_mk, kernel, project, leftPoint_tag, wb]
    using h

theorem schur_row (hq : 2 ≤ q) (ht : 0 < τ) (t : Path V q) (x : Fin q × Fin (m+1)) :
    (∑ y, ‖changed G e U τ t e (x,y)‖ * μ G e U τ t (G.right e) y) ≤ 1 :=
  Atom.schur_row G e (ν m t) (input q U) _ _ _ (wa_pos G e U ht t) (wb_pos G e U ht t)
    (normalizer_pos G e U ht t) (by simpa only [one_mul] using wa_row G e U hq τ t) x

theorem schur_col (hq : 2 ≤ q) (ht : 0 < τ) (t : Path V q) (y : Fin q × Fin (m+1)) :
    (∑ x, ‖changed G e U τ t e (x,y)‖ * μ G e U τ t (G.left e) x) ≤ 1 :=
  Atom.schur_col G e (ν m t) (input q U) _ _ _ (wa_pos G e U ht t) (wb_pos G e U ht t)
    (normalizer_pos G e U ht t) (by simpa only [one_mul] using wb_col G e U hq τ t) y

theorem changed_bound (hq : 2 ≤ q) (ht : 0 < τ) (hs : τ ≤ 1) (hU : ∀ z, ‖U e z‖ ≤ 1)
    (t : Path V q) (x y : Fin q × Fin (m+1)) :
    ‖changed G e U τ t e (x,y)‖ ≤ 4 / τ^2 :=
  Atom.change_bound G e (input q U) _ _ _ ht
    (fun _ => Maximal.W_lo _ _ _ _ _) (fun _ => Maximal.W_lo _ _ _ _ _)
    (normalizer_pos G e U ht t) (Maximal.m_hi hq (kernel_unit e U hU) ht hs _ _ t)
    (fun _ => hU _) x y

end Entangled.Grid
