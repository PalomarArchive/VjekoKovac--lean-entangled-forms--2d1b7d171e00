module

public import Entangled.GreenLocal
public import Entangled.GreenDecay
public import Entangled.LeafReduction
public import Entangled.LeafTonelli

@[expose] public section

/-!
# Theorem 2 for a pair of edges at exponents (2,2)

A selection has a leaf on each edge. Integrate by parts separately on the
two leaves. The decay of the kernel pays for the two shift factors, so that
the remaining envelope is integrable. The square estimates apply for every
fixed shift, with no equality between the two edge maps required.
-/

noncomputable section
namespace Entangled
open MeasureTheory Set Green Exponential
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem leaf_bound (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (e f : E) (hne : e ≠ f) (hall : ∀ g, g = e ∨ g = f) (S : Set V)
    (he : G.left e ∈ S) (hf : G.left f ∈ S) (hij : G.left e ≠ G.left f)
    (hil : G.left e ≠ G.right f) (hjk : G.left f ≠ G.right e) (B : ℝ) (hb : 0 ≤ B) :
    LeafBound G L S e f B := by
  classical
  let w (v : V → ℝ) := ENNReal.ofReal (16 * B) * envelope v
  have hw : Measurable w := measurable_const.mul (measurable_envelope V)
  have hfin : (∫⁻ v, w v) ≠ ∞ := by
    unfold w
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (envelope_finite V)).ne
  let c := 4 * √(jac G L e).toReal * √(jac G L f).toReal
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨(∫⁻ v, w v).toReal * c, mul_nonneg ENNReal.toReal_nonneg hc, ?_⟩
  intro φ hφ hk F hF hm hp
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, mul_assoc]
  refine leaf_tonelli G L ht e f φ F (fun a => (hF a).measurable) hp w hw ?_
  intro z T hT
  let u := (T,z)
  have hcont (a : E) := input_continuous G L a (F a) u (hF a)
  have hgood (a : E) : Good (input G L a (F a) u) := by
    obtain ⟨M, hM⟩ := hm a
    exact ⟨(hcont a).measurable, M, fun v => hM _⟩
  have hprod (v : V → ℝ) : graphProduct G F (coord L T z v) =
      input G L e (F e) u v * input G L f (F f) u v := by
    have hu : (Finset.univ : Finset E) = {e, f} := by
      ext a
      simp [hall a]
    rw [graphProduct, hu, Finset.prod_pair hne]
    rfl
  rw [local_change _ _ _ _ _ hT]
  simp_rw [hprod]
  exact dominated (hgood e) (hcont e) (hgood f) (hcont f) hij
    (input_free G L f (F f) u hij hil) (input_free G L e (F e) u hij.symm hjk) (φ z T)
    (hφ.cancel z T hT _ he) (hφ.cancel z T hT _ hf)
    (fun v => leafSize G L e (F e) v u) (fun v => leafSize G L f (F f) v u) w
    (size_input G L e (F e) u (hgood e) (hcont e))
    (size_input G L f (F f) u (hgood f) (hcont f))
    (decay (φ z T) _ _ hb (fun a ha b h => hk a ha b h z T hT))

theorem continuous_pair_general (G : Graph V E) (L : Forms V) (hcard : Fintype.card E = 2) :
    TheoremTwo G L (fun _ => 2) :=
  leaf_reduction G L hcard fun H ht e f hne hall S _ =>
    leaf_bound H L ht e f hne hall S

end Entangled
