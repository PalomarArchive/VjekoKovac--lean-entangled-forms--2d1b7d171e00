module

public import Entangled.PlaneModel

/-!
# Almost-everywhere differential identities for admissible stars

At a fixed scale the inputs to the cone differentials use only the two
centres on the distinguished edge. Fubini in the scaled shift transfers
their simultaneous regularity. Only adjacent vertices of the row need
the transversality hypothesis.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}

theorem measurable_regular {X : Type} [MeasurableSpace X] (n : ℕ) (τ : ℝ)
    (U : Fin (m+2) → Fin (m+2) → ℝ) (t : ℝ) {x y : X → ℝ}
    (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {z | Regular n τ U t (x z) (y z)} := by
  have hn : Measurable (fun z => (t, ![x z,y z])) := by
    refine measurable_const.prodMk (Measurable.of_eval fun i => ?_)
    fin_cases i
    · exact hx
    · exact hy
  have hc : MeasurableSet {z | At (normalData n τ U) t ![x z,y z]} :=
    (measurableSet_of_differentiableAt ℝ
      (fun p : ℝ × (Fin 2 → ℝ) => Cone.envelope (normalData n τ U) p.1 p.2)).preimage hn
  have hd (W : Fin (m+2) → Fin (m+2) → ℝ) {f : X → ℝ} (hf : Measurable f) :
      MeasurableSet {z | ∀ i, At (endpointData n τ W i) t (fun _ => f z)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_of_differentiableAt ℝ
        (fun p : ℝ × (Fin 1 → ℝ) => Cone.envelope (endpointData n τ W i) p.1 p.2)).preimage
        (measurable_const.prodMk (Measurable.of_eval (fun _ => hf)))
  convert hc.inter ((hd U hy).inter (hd (Function.swap U) hx)) using 1
  ext z
  exact ⟨fun h => ⟨h.center,h.left,h.right⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

namespace WindowData
variable (D : WindowData G P L n m) {r : V} {β a b : ℝ} {α : V → ℝ}
    {hα : ∀ i, α i ∈ Icc (1:ℝ) 2} {F : Functional V m}

def RegularAt (s : State V) : Prop :=
  Regular n D.τ (shiftEnvelope D.U D.e) s.1 (s.2 (G.left D.e)) (s.2 (G.right D.e))

omit [DecidableEq V] in
theorem regular_scaled (hL : Transverse G L) (ha : 0 < a) (b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂volume, D.RegularAt (point L t x) := by
  have hr := regular_shift_ae G L hL D.e n D.cutoff (shiftEnvelope_bounds D.unit D.e)
  have sub : Ioc a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans h.1
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) hr] with t hs
  have hm (i : V) : Measurable (fun x : Space V => (point L t x).2 i) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp
      ((point_C1 L).continuous.measurable.comp (measurable_const.prodMk measurable_id))))
  have hset : MeasurableSet {x : Space V | D.RegularAt (point L t x)} :=
    measurable_regular n _ _ t (hm (G.left D.e)) (hm (G.right D.e))
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset]
  exact (Measure.ae_ae_comm (p := fun z u => D.RegularAt (point L t (z,u))) hset).mpr
    (ae_of_all _ fun u => hs (t • u))

namespace Admissible

variable {D} (h : D.Admissible r β hα F)
include h

theorem good (hL : Transverse G L) {t : ℝ} {p : V → ℝ} (ht : 0 < t)
    (hreg : D.RegularAt (t,p)) : (D.model r β hα F).Good (t,p) := by
  let T := D.model r β hα F
  let a := (t,p)
  have hm := D.data_pos ht p
  have hE := h.smooth t p ht
  have hpos : ∀ i, 0 < α i := fun i => zero_lt_one.trans_le (hα i).1
  have hc : ContDiffAt ℝ 2 (T.E a) ((T.R a).mass t p) :=
    hE.comp _ (f := fun X => (D.data a,X)) (by fun_prop)
  have hv (i : V) (hi : i ≠ r) (hj : Joined G r i) :
      T.vel r r = α r ∧ T.vel i i = α i ∧ T.vel r i + T.vel i r = 0 :=
    (T.R a).velocity_pair L r i β hi (Reference.joined_det G L hL hi hj)
  have hrow : T.vel r r = α r := by
    obtain ⟨e,he|he⟩ := G.incident r
    · exact (hv (G.right e) (he.symm ▸ (G.distinct e).symm) ⟨e,by rw [he]⟩).1
    exact (hv (G.left e) (he.symm ▸ G.distinct e) ⟨e,by rw [he, Set.pair_comm]⟩).1
  refine ⟨pull_diff (p := p) n hreg (WeightData.energy_C1 n α hpos F hm ht p hE),
    fun i => pull_diff (p := p) n hreg (WeightData.current_C1 n α hpos F hm ht p hE i),
    hc.eventually (by norm_num) |>.mono (fun _ hd => hd.differentiableAt (by norm_num)),
    (hc.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiableAt_one,
    ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ (T.vel i i - 1) * _
    by_cases hi : i = r
    · subst i
      rw [hrow]
      exact mul_nonneg (sub_nonneg.mpr (hα r).1) (h.nonneg _ _ ht r)
    by_cases hj : Joined G r i
    · rw [(hv i hi hj).2.1]
      exact mul_nonneg (sub_nonneg.mpr (hα i).1) (h.nonneg _ _ ht i)
    rw [(h.inactive t p ht i hi hj).2.2, mul_zero]
  · intro i hi
    change (T.vel r i + T.vel i r) * (D.model r β hα F).Q (t,p) r i = 0
    by_cases hj : Joined G r i
    · rw [(hv i hi hj).2.2, zero_mul]
    rw [(h.inactive t p ht i hi hj).2.1, mul_zero]
  · intro i
    change T.vel i i * _ = α i * _
    by_cases hi : i = r
    · subst i; rw [hrow]
    by_cases hj : Joined G r i
    · rw [(hv i hi hj).2.1]
    rw [(h.inactive t p ht i hi hj).1, mul_zero, mul_zero]

theorem regularity (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) :
    (D.model r β hα F).Regularity a b := by
  have hpos : ∀ i, 0 < α i := fun i => zero_lt_one.trans_le (hα i).1
  have hs (t : ℝ) (p : V → ℝ) (ht : 0 < t) :=
    WeightData.energy_C1 n α hpos F (D.data_pos ht p) ht p (h.smooth t p ht)
  have hc (i : V) (t : ℝ) (p : V → ℝ) (ht : 0 < t) :=
    WeightData.current_C1 n α hpos F (D.data_pos ht p) ht p (h.smooth t p ht) i
  have hu := shiftEnvelope_bounds D.unit D.e
  refine ⟨?_, pull_continuousOn n _ _ D.cutoff hu hs L,
    fun x => pull_ac n _ _ D.cutoff hu hs L x ha (ha.trans_le hab),
    fun i t ht => pull_lip n _ _ D.cutoff hu (hc i) L ht⟩
  filter_upwards [D.regular_scaled hL ha b, ae_restrict_mem measurableSet_Ioc] with t hr ht
  exact hr.mono fun _ hx => h.good hL (ha.trans ht.1) hx

end Admissible
end WindowData
end Entangled.ContinuousGrid
