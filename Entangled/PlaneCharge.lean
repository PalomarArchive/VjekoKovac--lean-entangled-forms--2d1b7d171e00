module

public import Entangled.PlaneMotion

/-!
# Integrated variation budget in the heat inequality

The scale term pays the Gaussian first moment, and the space terms
pay once per vertex. The shift supremum stays inside the scale integral.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a b t A C : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m}


def variation (D : WindowData G P L n m) (t : ℝ) (p : V → ℝ) :=
  ENNReal.ofReal t * coneMotion n D.τ (shiftEnvelope D.U D.e) t
    (p (G.left D.e),p (G.right D.e))

theorem MotionBound.excess (h : D.MotionBound r β hα F A C)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ht : 0 < t) (x : Space V) (hr : D.RegularAt (point L t x))
    (hg : (D.model r β hα F).Good (point L t x)) :
    ENNReal.ofReal ((D.model r β hα F).excess t x) ≤
      ENNReal.ofReal (A * shiftForce x.2 + Fintype.card V * C) *
        D.variation t (point L t x).2 := by
  let T := D.model r β hα F
  let p := (point L t x).2
  have hd := shiftForce_nonneg x.2
  have hm (v : Velocity t) (k : ℝ) (hk : 0 ≤ k) :
      let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) hr v
      ENNReal.ofReal (k * (W.M 0 * W.e)) ≤ ENNReal.ofReal k * D.variation t p := by
    intro W
    rw [ENNReal.ofReal_mul hk]
    exact mul_le_mul_right (cone_motion n (G.distinct D.e) p ht D.cutoff
      (shiftEnvelope_bounds D.unit D.e) hr v) _
  rw [ENNReal.ofReal_add (mul_nonneg hA hd) (by positivity), add_mul]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · change ENNReal.ofReal |alongWeight T.energy (t,p) (t,t • x.2)| ≤ _
    rw [D.time_weight r β hα F p ht hr x.2 hg.energy, abs_mul, abs_of_nonneg hd]
    refine le_trans ?_ (hm (D.timeVelocity ht x.2) _ (mul_nonneg hA hd))
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (h.time t p ht hr _) hd).trans_eq (by ring)
  · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
    have he : ENNReal.ofReal (Fintype.card V * C) * D.variation t p =
        ∑ _ : V, ENNReal.ofReal C * D.variation t p := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, sum_const, card_univ,
        nsmul_eq_mul, mul_assoc]
    rw [show (point L t x).2 = p from rfl, he]
    refine sum_le_sum fun i _ => ?_
    let v := D.spaceVelocity r β hα F ht i hβ
    refine le_trans ?_ (hm v C hC)
    apply ENNReal.ofReal_le_ofReal
    have hk := mul_nonneg (zero_le_one.trans (Reference.velocityCost_one L))
      (add_nonneg zero_le_one hβ)
    have hw := D.space_weight r β hα F p ht hr i hβ (hg.current i)
    change max (|alongWeight (T.current i) (t,p) (T.spaceVector t i)| - T.Q (t,p) i i / 2) 0 ≤ _
    rw [hw, abs_mul, abs_of_nonneg hk]
    refine max_le (sub_le_iff_le_add'.mpr ?_) ?_
    · exact h.space t p ht hr v i
    · exact mul_nonneg hC (mul_nonneg (Weights.pos _).le (Weights.e_nonneg _))

variable [Nonempty E]

def cost (G : Graph V E) (L : Forms V) (n m : ℕ)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) :=
  allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))

omit [Fintype V] [DecidableEq V] in
theorem cost_finite (G : Graph V E) (L : Forms V) (n m : ℕ)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) : cost G L n m S < ∞ :=
  ENNReal.mul_lt_top (allEdgeBudget_finite G L) ENNReal.ofReal_lt_top

theorem MotionBound.charge (h : D.MotionBound r β hα F A C)
    (had : D.Admissible r β hα F)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (b : ℝ) (hβ : 0 < β) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (D.model r β hα F).ErrorBound a b ((8 * cost G L n m S) *
      ENNReal.ofReal (A * shiftLoss V β + Fintype.card V * C)) := by
  refine D.scaled_cost S hτ hm hn hS hL ha b hβ hA (by positivity : 0 ≤ Fintype.card V * C)
    (D.model r β hα F).excess ?_
  have sub : Ioc a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans h.1
  have hr := regular_shift_ae G L hL D.e n D.cutoff (shiftEnvelope_bounds D.unit D.e)
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) hr,
    ae_restrict_mem measurableSet_Ioc] with t hs ht u
  filter_upwards [hs (t • u)] with z hz
  exact h.excess hβ.le hA hC (ha.trans ht.1) (z,u) hz (had.good hL (ha.trans ht.1) hz)

end Entangled.ContinuousGrid.WindowData
