module

public import Entangled.Continuous
public import Entangled.Parameters
public import Entangled.Extension

@[expose] public section

/-!
# Continuous restricted-to-strong reduction

At a fixed positive interval of scales, the left hand side in the continuous graph bound
is the L¹ norm of a continuous real multilinear map of the edge inputs.
The one-scale estimate is used only to establish continuity and
integrability. Application of the restricted interpolation theorem
gives a constant independent of the truncation.
-/

noncomputable section
namespace Entangled.ContinuousReduction
open MeasureTheory Set Filter
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {L : Forms V} {φ : Family V} {p : E → ℝ} {a b : ℝ}

abbrev EdgeLp (p : E → ℝ) (i : E) : Type := Lp ℂ (ENNReal.ofReal (p i)) (volume : Measure Plane)

def rep (g : ∀ i, EdgeLp p i) (i : E) : Plane → ℂ := g i

omit [Fintype E] in
theorem inputs_rep (g : ∀ i, EdgeLp p i) : Inputs p (rep g) volume :=
  fun i => Lp.memLp (g i)

def slice (G : Graph V E) (L : Forms V) (φ : Family V) (F : E → Plane → ℂ)
    (T : ℝ) (z : Plane) (v : V → ℝ) :=
  graphProduct G F (coord L T z v) * φ z T v

/-- Each shifted edge projection preserves null sets, by transversality. -/
theorem shifted_edge_qmp (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (T : ℝ) (e : E) :
    QuasiMeasurePreserving
      (fun u : Plane × (V → ℝ) => edge G e (coord L T u.1 u.2))
      (volume.prod volume) volume := by
  let g (u : Plane × (V → ℝ)) := edge G e (coord L T u.1 u.2)
  have hg : Measurable g :=
    (measurable_edge G e).comp (((measurable_center L).comp measurable_fst).add
      (measurable_snd.const_smul T))
  refine ⟨hg, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply hg hs, Measure.prod_apply_symm (hg hs)]
  have he (v : V → ℝ) : volume ((fun z : Plane => (z,v)) ⁻¹' (g ⁻¹' s)) = 0 := by
    have hm : Measurable (fun z => edge G e (coord L T z v)) :=
      (measurable_edge G e).comp ((measurable_center L).add_const _)
    change volume ((fun z : Plane => edge G e (coord L T z v)) ⁻¹' s) = 0
    rw [← Measure.map_apply hm hs, affine_edge_map G L ht, Measure.smul_apply,
      hs0, smul_zero]
  simp_rw [he, lintegral_zero]

theorem slice_congr (ht : Transverse G L) (φ : Family V)
    {F F' : E → Plane → ℂ} (h : ∀ i, F i =ᵐ[volume] F' i) (T : ℝ) :
    ∀ᵐ z ∂volume, slice G L φ F T z =ᵐ[volume] slice G L φ F' T z := by
  have he : ∀ᵐ u ∂(volume.prod volume : Measure (Plane × (V → ℝ))),
      ∀ e, F e (edge G e (coord L T u.1 u.2)) = F' e (edge G e (coord L T u.1 u.2)) :=
    ae_all_iff.mpr fun e => (shifted_edge_qmp G L ht T e).ae_eq_comp (h e)
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz
  filter_upwards [hz] with v hv
  exact congrArg (· * φ z T v) (Finset.prod_congr rfl fun e _ => hv e)

theorem cost_congr (ht : Transverse G L) (φ : Family V) (ha : 0 < a) (b : ℝ)
    {F F' : E → Plane → ℂ} (h : ∀ i, F i =ᵐ[volume] F' i) :
    continuousCost G L φ F (Ioc a b) = continuousCost G L φ F' (Ioc a b) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  apply congrArg (· * ENNReal.ofReal T⁻¹)
  apply lintegral_congr_ae
  filter_upwards [slice_congr ht φ h T] with z hz
  rw [local_change G L φ F z (ha.trans hT.1), local_change G L φ F' z (ha.trans hT.1)]
  change absIntegral volume (slice G L φ F T z) = absIntegral volume (slice G L φ F' T z)
  unfold absIntegral
  rw [integrable_congr hz, integral_congr_ae hz]

variable [DecidableEq V]

/-- Fixed data at a finite truncation. No restricted estimate is assumed. -/
structure Data (G : Graph V E) (L : Forms V) (φ : Family V) (p : E → ℝ) (a b : ℝ) where
  ht : Transverse G L
  hp : Holder p
  P : Set V
  had : Admissible P φ
  B : ℝ
  hc : Controlled φ (Fintype.card V + 1) B
  ha : 0 < a
  hab : a ≤ b

abbrev outer (a b : ℝ) : Measure (ℝ × Plane) :=
  (volume.restrict (Ioc a b)).prod volume

/-- The extension to nonpositive scales is irrelevant to the integral. -/
def value (G : Graph V E) (L : Forms V) (φ : Family V) (a : ℝ)
    (g : ∀ i, EdgeLp p i) (u : ℝ × Plane) : ℂ :=
  u.1⁻¹ • ∫ v, slice G L φ (rep g) (max u.1 a) u.2 v

variable (D : Data G L φ p a b)
include D

theorem joint_slice (g : ∀ i, EdgeLp p i) :
    StronglyMeasurable (Function.uncurry (fun u : ℝ × Plane =>
      slice G L φ (rep g) (max u.1 a) u.2)) := by
  let τ (u : (ℝ × Plane) × (V → ℝ)) : Ioi (0 : ℝ) :=
    ⟨max u.1.1 a, D.ha.trans_le (le_max_right _ _)⟩
  have hτ : Measurable τ := (measurable_fst.fst.max measurable_const).subtype_mk
  have he := D.had.joint.comp (measurable_fst.snd.prodMk (hτ.prodMk measurable_snd))
  apply Measurable.stronglyMeasurable
  apply Measurable.mul _ he
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  exact (Lp.stronglyMeasurable (g i)).measurable.comp ((measurable_edge G i).comp
    (((measurable_center L).comp measurable_fst.snd).add
      (hτ.subtype_val.smul measurable_snd)))

theorem value_measurable (g : ∀ i, EdgeLp p i) :
    Measurable (value G L φ a g) :=
  measurable_fst.inv.smul (joint_slice D g).integral_prod_right.measurable

theorem integrable_slice (g : ∀ i, EdgeLp p i) {T : ℝ} (hT : a < T) :
    ∀ᵐ z ∂volume, Integrable (slice G L φ (rep g) T z) volume := by
  exact Eventually.of_forall fun z =>
    shifted_integrable G L D.ht p D.hp _ (inputs_rep g) φ z (D.ha.trans hT)

/-- For a fixed truncation the L¹ seminorm equals the exact nonnegative
cost, with the original Bochner integrability guard. -/
theorem value_norm (g : ∀ i, EdgeLp p i) :
    eLpNorm (value G L φ a g) 1 (outer a b) =
      continuousCost G L φ (rep g) (Ioc a b) := by
  have hm := value_measurable D g
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, outer,
    lintegral_prod _ hm.enorm.aemeasurable, continuousCost]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  have hpos := D.ha.trans hT.1
  unfold scaleCost
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [integrable_slice D g hT.1] with z hz
  rw [local_change G L φ (rep g) z hpos]
  change ‖T⁻¹ • ∫ v, slice G L φ (rep g) (max T a) z v‖ₑ =
    absIntegral volume (slice G L φ (rep g) T z) * ENNReal.ofReal T⁻¹
  rw [max_eq_left hT.1.le, enorm_smul, Real.enorm_eq_ofReal_abs,
    abs_of_pos (inv_pos.mpr hpos), absIntegral, ite_eq_left hz, mul_comm]

theorem value_memLp (g : ∀ i, EdgeLp p i) : MemLp (value G L φ a g) 1 (outer a b) := by
  change eLpNorm (value G L φ a g) 1 (outer a b) < ∞
  rw [value_norm D]
  exact (continuous_truncation G L D.ht p D.hp _ (inputs_rep g) φ D.B D.hc a b D.ha D.hab).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (factor_finite G L p D.hp _)
      (normProduct_lt_top (inputs_rep g))) ENNReal.ofReal_lt_top)

omit D [DecidableEq V] in
theorem slice_update [DecidableEq E] (g : ∀ i, EdgeLp p i) (i : E) (x : EdgeLp p i)
    (T : ℝ) (z : Plane) (v : V → ℝ) :
    slice G L φ (rep (Function.update g i x)) T z v =
      x (edge G i (coord L T z v)) * ((∏ j ∈ Finset.univ.erase i,
        g j (edge G j (coord L T z v))) * φ z T v) := by
  unfold slice graphProduct rep
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem value_add [DecidableEq E] (g : ∀ i, EdgeLp p i) (i : E) (x y : EdgeLp p i) :
    value G L φ a (Function.update g i (x + y)) =ᵐ[outer a b]
      value G L φ a (Function.update g i x) + value G L φ a (Function.update g i y) := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (value_measurable D _) ((value_measurable D _).add (value_measurable D _)))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  have he := (shifted_edge_qmp G L D.ht T i).ae_eq_comp (Lp.coeFn_add x y)
  filter_upwards [integrable_slice D (Function.update g i x) hT.1,
    integrable_slice D (Function.update g i y) hT.1, Measure.ae_ae_of_ae_prod he] with z hx hy hz
  simp only [Pi.add_apply, value, max_eq_left hT.1.le]
  rw [← smul_add, ← integral_add hx hy]
  apply congrArg (T⁻¹ • ·)
  apply integral_congr_ae
  filter_upwards [hz] with v hv
  change (x + y) (edge G i (coord L T z v)) =
    x (edge G i (coord L T z v)) + y (edge G i (coord L T z v)) at hv
  simp only [slice_update, hv, add_mul]

theorem value_smul [DecidableEq E] (g : ∀ i, EdgeLp p i) (i : E) (c : ℝ) (x : EdgeLp p i) :
    value G L φ a (Function.update g i (c • x)) =ᵐ[outer a b]
      c • value G L φ a (Function.update g i x) := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (value_measurable D _) (measurable_const.smul (value_measurable D _)))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  have he := (shifted_edge_qmp G L D.ht T i).ae_eq_comp (Lp.coeFn_smul c x)
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz
  change value G L φ a (Function.update g i (c • x)) (T,z) = c • value G L φ a (Function.update g i x) (T,z)
  simp only [value, max_eq_left hT.1.le]
  rw [smul_comm c, ← integral_smul c]
  apply congrArg (T⁻¹ • ·)
  apply integral_congr_ae
  filter_upwards [hz] with v hv
  change (c • x) (edge G i (coord L T z v)) = c • x (edge G i (coord L T z v)) at hv
  simp only [slice_update, hv, smul_mul_assoc]

/-- The signed output with measure dT dz. The factor 1/T occurs in the value. -/
def linearized (D : Data G L φ p a b) :
    MultilinearMap ℝ (EdgeLp p) (Lp ℂ 1 (outer a b)) where
  toFun g := (value_memLp D g).toLp _
  map_update_add' := by
    intro _ g i x y
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((value_add D g i x y).trans ?_)
    exact ((Lp.coeFn_add _ _).trans
      ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
  map_update_smul' := by
    intro _ g i c x
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((value_smul D g i c x).trans ?_)
    refine ((Lp.coeFn_smul c _).trans ?_).symm
    exact (MemLp.coeFn_toLp (value_memLp D (Function.update g i x))).fun_comp (fun z : ℂ => c • z)

theorem linearized_norm (g : ∀ i, EdgeLp p i) :
    ‖linearized D g‖ₑ = continuousCost G L φ (rep g) (Ioc a b) :=
  (Lp.enorm_toLp (value_memLp D g)).trans (value_norm D g)


theorem linearized_bound (g : ∀ i, EdgeLp p i) :
    ‖linearized D g‖ ≤ (factor G L p D.B * ENNReal.ofReal (Real.log (b/a))).toReal *
      ∏ i, ‖g i‖ := by
  have hh := continuous_truncation G L D.ht p D.hp _ (inputs_rep g) φ D.B D.hc a b D.ha D.hab
  rw [mul_right_comm] at hh
  have htop := ENNReal.mul_lt_top (ENNReal.mul_lt_top (factor_finite G L p D.hp D.B)
    (ENNReal.ofReal_lt_top (r := Real.log (b/a)))) (normProduct_lt_top (inputs_rep g))
  rw [← toReal_enorm, linearized_norm]
  apply (ENNReal.toReal_mono htop.ne hh).trans_eq
  rw [ENNReal.toReal_mul, normProduct, ENNReal.toReal_prod]
  simp only [Lp.norm_def, rep]

variable [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))]

/-- Continuity uses the finite logarithmic interval bound. -/
def operator (D : Data G L φ p a b) :
    ContinuousMultilinearMap ℝ (EdgeLp p) (Lp ℂ 1 (outer a b)) :=
  (linearized D).mkContinuous _ (linearized_bound D)

theorem operator_norm (g : ∀ i, EdgeLp p i) :
    ‖operator D g‖ₑ = continuousCost G L φ (rep g) (Ioc a b) :=
  linearized_norm D g

omit D
variable [Nonempty E]

/-- Restricted bound for all simple functions supported on nonnull sets
of finite measure. The same constants must work for all truncations. -/
def Restricted (G : Graph V E) (L : Forms V) (φ : Family V) (A C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
  ∀ (S : E → Set Plane) (f : E → SimpleFunc Plane ℂ),
    (∀ i, MeasurableSet (S i) ∧ volume (S i) ≠ 0 ∧ volume (S i) ≠ ∞) →
    (∀ i x, ‖f i x‖ ≤ 1) → (∀ i x, x ∉ S i → f i x = 0) →
    continuousCost G L φ (fun i => f i) (Ioc a b) ≤
      ENNReal.ofReal (A * restrictedCost C (fun i => volume.real (S i)))

private theorem cost_nonneg (C : ℝ) (n : E → ℝ) (hn : ∀ i, 0 < n i) :
    0 ≤ restrictedCost C n := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty n
  have h := Finset.le_sup' n (Finset.mem_univ i)
  unfold restrictedCost
  dsimp only
  rw [hi]
  refine mul_nonneg (hn i).le (Real.rpow_nonneg (Real.log_nonneg ?_) _)
  linarith [(one_le_div₀ (hn i)).mpr h]

include D in
theorem restricted_operator {A C : ℝ} (hA : 0 ≤ A) (hr : Restricted G L φ A C)
    (S : E → Set Plane) (g : ∀ i, EdgeLp p i) (hg : ∀ i, SimplePiece (g i) (S i)) :
    ‖operator D g‖ ≤ A * restrictedCost C (fun i => volume.real (S i)) := by
  classical
  choose f hf using fun i => (hg i).2.2.2
  have hp (i : E) : 0 < volume.real (S i) :=
    ENNReal.toReal_pos (hg i).2.1 (hg i).2.2.1
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (cost_nonneg C _ hp))).mp
  rw [ofReal_norm, operator_norm]
  have he : ∀ i, rep g i =ᵐ[volume] (f i : Plane → ℂ) := fun i => (hf i).1.symm
  rw [cost_congr D.ht φ D.ha b he]
  exact hr a b D.ha D.hab S f (fun i => ⟨(hg i).1, (hg i).2.1, (hg i).2.2.1⟩)
    (fun i => (hf i).2.1) (fun i => (hf i).2.2)

omit [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))] in
/-- Uniform in the family and the length of the truncation. No boundedness
or rectangular-grid assumption on the final inputs is needed. -/
theorem strong_of_restricted (p : E → ℝ) (hp : Holder p) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (G : Graph V E) (L : Forms V), Transverse G L →
    ∀ (P : Set V) (φ : Family V), Admissible P φ →
    ∀ R : ℝ, Controlled φ (Fintype.card V + 1) R →
    ∀ A : ℝ, 0 ≤ A → Restricted G L φ A C →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal (A * B) * normProduct p F volume := by
  have hs : ∑ i, (p i)⁻¹ = 1 := by simpa only [one_div] using hp.total
  let : ∀ i, Fact (1 ≤ ENNReal.ofReal (p i)) := fun i =>
    ⟨ENNReal.one_le_ofReal.mpr (hp.interior i).le⟩
  obtain ⟨B,hB,h⟩ := lpRestrictedToStrong.{0,0,0,0} p hp.interior hs hC
  refine ⟨B,hB,?_⟩
  intro G L ht P φ had R hc A hA hr F hF
  apply (continuous_exhaustion G L φ F _).mpr
  intro a b ha hab
  let D : Data G L φ p a b := ⟨ht,hp,P,had,R,hc,ha,hab⟩
  let g (i : E) : EdgeLp p i := (hF i).toLp (F i)
  have he : ∀ i, F i =ᵐ[volume] rep g i := fun i => (hF i).coeFn_toLp.symm
  have hh := h Plane volume ℂ _ (operator D) A hA (restricted_operator D hA hr) g
  rw [cost_congr ht φ ha b he, ← operator_norm D]
  have hh' := ENNReal.ofReal_le_ofReal hh
  rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hA hB.le),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)] at hh'
  simpa only [ofReal_norm, g, Lp.enorm_toLp, normProduct] using hh'

omit [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))] in
/-- The remaining restricted estimate, if proved uniformly over all allowed
kernel families and selected vertex sets, implies the original full target.
The order of the seminorms may be enlarged to include the envelope order. -/
theorem theoremTwo_of_restricted (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B → Restricted G L φ A C) :
    TheoremTwo G L p := by
  intro ht hp
  obtain ⟨d,C,hC,h₁⟩ := h ht hp
  obtain ⟨K,hK,h₂⟩ := strong_of_restricted (V := V) p hp hC
  refine ⟨max d (Fintype.card V + 1), ?_⟩
  intro B hB
  obtain ⟨A,hA,h₃⟩ := h₁ B hB
  refine ⟨A * K, mul_nonneg hA hK.le, ?_⟩
  intro P hP φ had hc F hF
  have hc' (k : ℕ) (hk : k ≤ max d (Fintype.card V + 1)) : Controlled φ k B :=
    fun i hi j hj => hc i (hi.trans hk) j (hj.trans hk)
  exact h₂ G L ht P φ had B (hc' _ (le_max_right _ _)) A hA
    (h₃ P hP φ had (hc' _ (le_max_left _ _))) F hF

end Entangled.ContinuousReduction
