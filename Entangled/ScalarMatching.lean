module

public import Entangled.ScalarBudget
public import Entangled.DyadicReduction
public import Entangled.Matching

@[expose] public section

/-!
# The open Hölder range on two disjoint edges

For simple inputs bounded by indicators, the local averages are scalar
martingales. The centered Cauchy–Schwarz estimate bounds the charge by the
product of the two conditional standard deviations. The scalar potential
gives a restricted estimate uniform in the depth. Interpolation and the
passage to arbitrary measurable inputs use the general dyadic reduction.
-/

noncomputable section
namespace Entangled
open MeasureTheory Finset
open scoped ENNReal

/-- Two complex martingales, each dominated by a real martingale.
The first dominating martingale has controlled growth. -/
theorem scalar_tree {D : Type*} [Fintype D]
    (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d) (hp : ∀ t, ∑ d, w t d = 1)
    (u v : List D → ℝ) (a b : List D → ℂ) (r : List D → ℝ)
    (ha : ∀ t, ‖a t‖ ≤ u t) (hb : ∀ t, ‖b t‖ ≤ v t)
    (hu : ∀ t, u t ≤ 1) (hv : ∀ t, v t ≤ 1)
    {K : ℝ} (hK : 1 ≤ K) (hg : ∀ t d, u (d :: t) ≤ K * u t)
    (hmu : ∀ t, ∑ d, w t d * u (d :: t) = u t)
    (hmv : ∀ t, ∑ d, w t d * v (d :: t) = v t)
    (hma : ∀ t, ∑ d, w t d • a (d :: t) = a t)
    (hmb : ∀ t, ∑ d, w t d • b (d :: t) = b t)
    (hr : ∀ t, r t ^ 2 ≤ (∑ d, w t d * ‖a (d :: t) - a t‖^2) *
      (∑ d, w t d * ‖b (d :: t) - b t‖^2))
    (N : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∑ n ∈ range N, level w n [] r ≤
      (scalarCost K * Real.log (4/c)) * u [] + (2*c)*v [] := by
  let Ψ (t : List D) := scalarPotential K c (u t) (a t) (b t)
  have he (f : List D → ℝ) (h : ∀ t, ∑ d, w t d * f (d :: t) = f t) :
      level w N [] f = f [] := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [level_last]
      simp_rw [h]
      exact ih
  have h₀ : 0 ≤ Ψ [] := scalar_lower hK hc ((norm_nonneg _).trans (ha [])) _ _
  have hstep (t : List D) : r t ≤ (∑ d, w t d * Ψ (d :: t)) - Ψ t :=
    scalar_step (w t) (hw t) (hp t) (fun d ↦ u (d :: t)) (fun d ↦ a (d :: t))
      (fun d ↦ b (d :: t)) hK hc (ha t) ((hb t).trans (hv t))
      (fun d ↦ ha (d :: t)) (fun d ↦ (hb (d :: t)).trans (hv _))
      (hg t) (hmu t) (hma t) (hmb t) (hr t)
  refine (tree_telescope hw N r Ψ (fun t _ ↦ hstep t)).trans ((sub_le_self _ h₀).trans ?_)
  refine (level_mono hw N [] (g := fun t ↦
    (scalarCost K * Real.log (4/c)) * u t + (2*c)*v t)
    (fun t _ ↦ scalar_upper hK hc hc1 (hu t) (ha t) (hb t) (hv t))).trans_eq ?_
  rw [level_add, level_mul, level_mul, he u hmu, he v hmv]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- The charge estimate from the Hilbert space argument, with the two
conditional variances still separate. -/
theorem matching_local_CS (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) (t : Path V q) :
    charge G σ F t ^ 2 ≤
      (∑ d, w t d * ‖mean G e (F e) (d :: t) - mean G e (F e) t‖^2) *
      (∑ d, w t d * ‖mean G f (F f) (d :: t) - mean G f (F f) t‖^2) := by
  classical
  have hset : Finset.univ = ({e,f} : Finset E) := by ext i; simp [hall i]
  have hp : Holder (fun _ : E ↦ (2 : ℝ)) := by
    constructor
    · intro; norm_num
    · rw [hset, Finset.sum_pair hne]; norm_num
  have hin : Inputs (fun _ ↦ 2) F square := fun i ↦ by simpa using hF i
  have hi (s : Path V q) : (∫ x, graphProduct G F x ∂boxMeasure s) =
      mean G e (F e) s * mean G f (F f) s := by
    simp only [graphProduct, hset, Finset.prod_pair hne]
    exact disjoint_edge_integral G hq s e f hd (F e) (F f)
      (box_edge_memLp G hq e (hF e) s).aemeasurable
      (box_edge_memLp G hq f (hF f) s).aemeasurable
  rw [charge, integral_mask_split hq σ t G F (fun _ ↦ box_integrable G hq _ hp F hin _)]
  simp_rw [hi, Finset.smul_sum]
  rw [variance_uniform G hq w hw e (F e) (hF e), variance_uniform G hq w hw f (F f) (hF f)]
  exact centered_CS G P hP σ hs t e f (fun d ↦ mean G e (F e) (d :: t))
    (fun d ↦ mean G f (F f) (d :: t))
    (fun hl hr ↦ mean_child_eq G hq e (F e) (hF e) t hl hr)
    (fun hl hr ↦ mean_child_eq G hq f (F f) (hF f) t hl hr)
    (mean G e (F e) t) (mean G f (F f) t)

omit [Fintype V] [DecidableEq V] in
private theorem scalar_square_prob : IsProbabilityMeasure square := by
  have := cell_probability 0 zero_lt_one
  unfold square
  infer_instance

private theorem matching_budget (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (S : E → Set Plane) (hS : ∀ i, MeasurableSet (S i))
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1)
    (hZ : ∀ i x, x ∉ S i → F i x = 0)
    (N : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∑ n ∈ range N, level w n [] (charge G σ (fun i ↦ F i)) ≤
      (scalarCost (Fintype.card (Digit V q)) * Real.log (4/c)) * square.real (S e) +
        (2*c)*square.real (S f) := by
  let K := (Fintype.card (Digit V q) : ℝ)
  have hK : 1 ≤ K := by
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    unfold K
    exact_mod_cast (show 1 ≤ Fintype.card (Digit V q) from Fintype.card_pos)
  have hK' := zero_lt_one.trans_le hK
  have := scalar_square_prob
  have hL (i : E) : MemLp (F i) 2 square :=
    MemLp.of_bound (F i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hF i))
  let u (i : E) (t : Path V q) := ∫ x, ‖F i (edge G i x)‖ ∂boxMeasure t
  have hu (i : E) (t : Path V q) : ‖mean G i (F i) t‖ ≤ u i t :=
    norm_integral_le_integral_norm _
  have hi (i : E) (t : Path V q) :
      Integrable (fun x ↦ ‖F i (edge G i x)‖) (boxMeasure t) := by
    have := box_probability hq t
    exact (((box_edge_memLp G hq i (hL i) t).comp_of_map
      (measurable_edge G i).aemeasurable).integrable (by norm_num)).norm
  have hu1 (i : E) (t : Path V q) : u i t ≤ 1 := by
    have := box_probability hq t
    have h := integral_mono (hi i t) (integrable_const (1 : ℝ)) (fun x ↦ hF i _)
    simpa [u] using h
  have hm (r : Path V q → Digit V q → ℝ) (hr : Law G r) (i : E) (t : Path V q) :
      ∑ d, r t d * u i (d :: t) = u i t :=
    conditional_edge G hq r hr i (fun x ↦ ‖F i x‖) (hi i) (hL i).aestronglyMeasurable.norm t
  have hg (t : Path V q) (d : Digit V q) : u e (d :: t) ≤ K * u e t := by
    rw [← inv_mul_le_iff₀ hK']
    refine le_trans ?_ (hm _ (uniform_law G hq) e t).le
    exact single_le_sum (f := fun z ↦ K⁻¹ * u e (z :: t))
      (fun z _ ↦ mul_nonneg (inv_nonneg.mpr hK'.le) ((norm_nonneg _).trans (hu e (z :: t))))
      (mem_univ d)
  have hr (i : E) : u i [] ≤ square.real (S i) := by
    unfold u
    rw [← integral_map (measurable_edge G i).aemeasurable
      (box_edge_memLp G hq i (hL i) ([] : Path V q)).aestronglyMeasurable.norm, box_edge G hq]
    change (∫ x, ‖F i x‖ ∂square) ≤ _
    have ht : Integrable ((S i).indicator (fun _ ↦ (1 : ℝ))) square :=
      (integrable_indicator_iff (hS i)).mpr (integrableOn_const (measure_ne_top _ _))
    apply le_trans (integral_mono ((hL i).integrable (by norm_num)).norm ht ?_)
    · rw [integral_indicator_const _ (hS i), smul_eq_mul, mul_one]
    · intro x
      by_cases hx : x ∈ S i
      · rw [Set.indicator_of_mem hx]
        exact hF i x
      · simp [Set.indicator_of_notMem hx, hZ i x hx, norm_zero]
  have h₁ : 0 ≤ scalarCost K * Real.log (4/c) := by
    have := zero_lt_one.trans_le (scalar_log hc hc1)
    unfold scalarCost
    positivity
  exact (scalar_tree w hw.nonneg hw.prob (u e) (u f) (mean G e (F e)) (mean G f (F f))
    (charge G σ (fun i ↦ F i)) (hu e) (hu f) (hu1 e) (hu1 f) hK hg (hm w hw e) (hm w hw f)
    (mean_child_average G hq w hw e (F e) (hL e)) (mean_child_average G hq w hw f (F f) (hL f))
    (matching_local_CS G e f hne hall hd hq P hP w hw σ hs (fun i ↦ F i) hL)
    N hc hc1).trans (add_le_add (mul_le_mul_of_nonneg_left (hr e) h₁)
      (mul_le_mul_of_nonneg_left (hr f) (by positivity)))

/-- Uniform restricted estimate, with first power of the logarithmic loss.
The roles of the edges are interchanged when the second area is smaller. -/
theorem matching_restricted [Nonempty E] (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (hq : 2 ≤ q) :
    RestrictedDyadic G q (scalarCost (Fintype.card (Digit V q)) + 2) 1 := by
  intro P hP w hw σ hs N S hS hS0 hSfin F hF hZ
  let n (i : E) := square.real (S i)
  have hn (i : E) : 0 < n i := ENNReal.toReal_pos (hS0 i) (hSfin i)
  rcases le_total (n e) (n f) with h | h
  · exact scalar_restrict n hn e f hall h
      (matching_budget G e f hne hall hd hq P hP w hw σ hs S hS F hF hZ N)
  · have hall' (i : E) : i = f ∨ i = e := (hall i).symm
    exact scalar_restrict n hn f e hall' h
      (matching_budget G f e hne.symm hall' hd.symm hq P hP w hw σ hs S hS F hF hZ N)

/-- Theorem 1 for two disjoint edges, with all exponents in the open
Hölder range, all admissible box-dependent laws and complex inputs. -/
theorem matching_all_p (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p := by
  intro hq
  have : Nonempty E := ⟨e⟩
  exact dyadic_reduction G q p _ _ (by unfold scalarCost; positivity) zero_lt_one
    (matching_restricted G e f hne hall hd hq) hq

end Entangled
