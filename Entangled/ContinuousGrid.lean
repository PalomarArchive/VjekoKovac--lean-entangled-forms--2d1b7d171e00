module

public import Entangled.ContinuousGridInterpolation
public import Entangled.ContinuousGridCells

/-!
# Reduction of the continuous graph bound to arrays on bounded squares

The test inputs are constant on a finite dyadic mesh of a square and vanish
outside it. We interpolate the tests on the finite space of cells, take a
limit of samples of Schwartz functions with the square fixed, and then
exhaust the plane. The truncation in the scale variable is removed last.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Filter Set ContinuousReduction
open scoped ENNReal Topology SchwartzMap

variable {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    {G : Graph V E} {L : Forms V} {φ : Family V} {p : E → ℝ} {a b : ℝ}

/-- Interpret a finite table as a function on the plane, zero outside the square. -/
def values (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (i : E) : Plane → ℂ :=
  (box n).indicator (U i ∘ project n m)

/-- Uniform restricted estimate for the original kernel and arbitrary finite
scale interval. The support bound on each edge is the area of its cells. -/
def Tests (G : Graph V E) (L : Forms V) (φ : Family V) (A C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
  ∀ n k : ℕ, 0 < n →
    let m := 2^k - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      continuousCost G L φ (values n m U) (Ioc a b) ≤
        ENNReal.ofReal (A * restrictedCost C
          (fun i => (S i).card * (((2:ℕ):ℝ) * (n:ℝ) / ((m:ℝ) + 1)) ^ 2))

private theorem cost_nonneg (C : ℝ) (n : E → ℝ) (hn : ∀ i, 0 < n i) :
    0 ≤ restrictedCost C n := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty n
  have h := Finset.le_sup' n (Finset.mem_univ i)
  unfold restrictedCost
  dsimp only
  rw [hi]
  refine mul_nonneg (hn i).le (Real.rpow_nonneg (Real.log_nonneg ?_) _)
  linarith [(one_le_div₀ (hn i)).mpr h]

variable [DecidableEq V]

section Box
variable [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))]

/-- Restrict the input spaces to a fixed square by isometric zero extension. -/
def boxOperator (D : Data G L φ p a b) (n : ℕ) :
    ContinuousMultilinearMap ℝ (BoxLp n p) (Lp ℂ 1 (outer a b)) :=
  (operator D).compContinuousLinearMap
    (fun i => (extend n (ENNReal.ofReal (p i))).toContinuousLinearMap)

theorem table_bound (D : Data G L φ p a b) {A C : ℝ} (hA : 0 ≤ A) (hr : Tests G L φ A C)
    (n k : ℕ) (hn : 0 < n) :
    let m := 2^k - 1
    let μ := (onBox n).map (project n m)
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
    ∀ (v : ∀ i, BoxLp n p i), (∀ i, (U i ∘ project n m) =ᵐ[onBox n] v i) →
      ‖boxOperator D n v‖ ≤ A * restrictedCost C (fun i => ∑ x ∈ S i, μ.real {x}) := by
  intro m μ S hS U hU hZ v hv
  let g (i : E) : EdgeLp p i := extend n _ (v i)
  have he (i : E) : rep g i =ᵐ[volume] values n m U i :=
    (extend_ae n (v i)).trans ((ae_eq_restrict_iff_indicator_ae_eq (box_measurable n)).mp
      (hv i).symm)
  have hmass (i : E) : (∑ x ∈ S i, μ.real {x}) =
      (S i).card * (2 * (n:ℝ) / ((m:ℝ) + 1)) ^ 2 := by
    simp [μ, onBox, project_mass n m hn]
  have hp (i : E) : 0 < ∑ x ∈ S i, μ.real {x} := by
    have := Finset.card_pos.mpr (hS i)
    rw [hmass]
    positivity
  change ‖operator D g‖ ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (cost_nonneg C _ hp))).mp
  rw [ofReal_norm, operator_norm, cost_congr D.ht φ D.ha b he]
  simp_rw [hmass]
  exact hr a b D.ha D.hab n k hn S hS U hU hZ

omit [Nonempty E] in
theorem via_boxes (D : Data G L φ p a b) {K : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ v : ∀ i, BoxLp n p i,
      ‖boxOperator D n v‖ ≤ K * ∏ i, ‖v i‖)
    (g : ∀ i, EdgeLp p i) : ‖operator D g‖ ≤ K * ∏ i, ‖g i‖ := by
  have hc : IsClosed {v | ‖operator D v‖ ≤ K * ∏ i, ‖v i‖} :=
    isClosed_le (operator D).cont.norm
      (continuous_const.mul (continuous_finsetProd Finset.univ (fun i _ => (continuous_apply i).norm)))
  let gn (n : ℕ) (i : E) : EdgeLp p i := extend n _ (restrictInput n (g i))
  have ht : Tendsto gn atTop (𝓝 g) := tendsto_pi_nhds.mpr fun i =>
    truncation_tendsto (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (D.hp.interior i))).ne'
      ENNReal.ofReal_ne_top _
  apply hc.mem_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ‖operator D (gn n)‖ ≤ K * ∏ i, ‖extend n _ (restrictInput n (g i))‖
  simp only [LinearIsometry.norm_map]
  exact h n hn (fun i => restrictInput n (g i))

end Box

/-- Uniform finite-array tests imply the continuous bound for all inputs. -/
theorem strong_of_grids (p : E → ℝ) (hp : Holder p) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (G : Graph V E) (L : Forms V), Transverse G L →
    ∀ (P : Set V) (φ : Family V), Admissible P φ →
    ∀ R : ℝ, Controlled φ (Fintype.card V + 1) R →
    ∀ A : ℝ, 0 ≤ A → Tests G L φ A C →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal (A * B) * normProduct p F volume := by
  let : ∀ i, Fact (1 ≤ ENNReal.ofReal (p i)) := fun i =>
    ⟨ENNReal.one_le_ofReal.mpr (hp.interior i).le⟩
  obtain ⟨B,hB,hT⟩ := grid_interpolation hp hC
  refine ⟨B,hB,?_⟩
  intro G L ht P φ had R hc A hA hr F hF
  apply (continuous_exhaustion G L φ F _).mpr
  intro a b ha hab
  let D : Data G L φ p a b := ⟨ht,hp,P,had,R,hc,ha,hab⟩
  let g (i : E) : EdgeLp p i := (hF i).toLp (F i)
  have he : ∀ i, F i =ᵐ[volume] rep g i := fun i => (hF i).coeFn_toLp.symm
  have hh : ‖operator D g‖ ≤ A * B * ∏ i, ‖g i‖ := by
    refine via_boxes D ?_ g
    intro n hn v
    let r (k : ℕ) := corner n (2^k-1) ∘ project n (2^k-1)
    have hm (k : ℕ) : Measurable (r k) :=
      (measurable_of_finite _).comp (project_measurable _ _)
    refine via_samples n hp (boxOperator D n) (A*B) r hm (corner_tendsto n hn) ?_ v
    intro f k hf
    let m := 2^k - 1
    let μ := (onBox n).map (project n m)
    have hmp : MeasurePreserving (project n m) (onBox n) μ := ⟨project_measurable _ _, rfl⟩
    exact hT n _ _ μ (project n m) hmp (boxOperator D n) A hA
      (table_bound D hA hr n k hn) (fun i => (f i) ∘ corner n m) hf
  rw [cost_congr ht φ ha b he, ← operator_norm D]
  have hh' := ENNReal.ofReal_le_ofReal hh
  rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hA hB.le),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)] at hh'
  simpa only [ofReal_norm, g, Lp.enorm_toLp, normProduct] using hh'

/-- The box size, mesh and finite scale interval are all quantified
after the constant. The conclusion has no grid or truncation restriction. -/
theorem theoremTwo_of_grids (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B → Tests G L φ A C) :
    TheoremTwo G L p := by
  intro ht hp
  obtain ⟨d,C,hC,h₁⟩ := h ht hp
  obtain ⟨K,hK,h₂⟩ := strong_of_grids (V := V) p hp hC
  refine ⟨max d (Fintype.card V + 1), ?_⟩
  intro B hB
  obtain ⟨A,hA,h₃⟩ := h₁ B hB
  refine ⟨A * K, mul_nonneg hA hK.le, ?_⟩
  intro P hP φ had hc F hF
  have hc' (k : ℕ) (hk : k ≤ max d (Fintype.card V + 1)) : Controlled φ k B :=
    fun i hi j hj => hc i (hi.trans hk) j (hj.trans hk)
  exact h₂ G L ht P φ had B (hc' _ (le_max_right _ _)) A hA
    (h₃ P hP φ had (hc' _ (le_max_left _ _))) F hF

end Entangled.ContinuousGrid
