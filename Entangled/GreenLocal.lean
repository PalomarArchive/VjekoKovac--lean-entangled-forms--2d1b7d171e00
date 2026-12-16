module

public import Entangled.GreenPair
public import Entangled.LeafEnergyDef

@[expose] public section

/-!
# Domination by the two leaf sizes

This step takes absolute values after integration by parts. The cost of
rescaling the two shifts is at most two powers of the radial weight.
-/

noncomputable section
namespace Entangled.Green
open MeasureTheory Set SchwartzMap Exponential
open scoped ENNReal LineDeriv

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def input (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ) (u : ℝ × Plane) :
    Input V := fun v => g (edge G e (coord L u.1 u.2 v))

omit [Fintype V] [DecidableEq V] in
theorem input_continuous (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ)
    (u : ℝ × Plane) (hg : Continuous g) : Continuous (input G L e g u) := by
  apply hg.comp (f := fun v => edge G e (coord L u.1 u.2 v))
  simp only [edge, coord, Pi.add_apply, Pi.smul_apply]
  fun_prop

omit [Fintype V] in
theorem input_free (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ)
    (u : ℝ × Plane) {i : V} (hi : i ≠ G.left e) (hj : i ≠ G.right e) :
    Free i (input G L e g u) := by
  intro v t
  simp [input, edge, coord, dir, Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj.symm]

omit [Fintype V] in
theorem op_input (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ)
    (u : ℝ × Plane) (v : V → ℝ) :
    op W (G.left e) (input G L e g u) v = leafWave G L e g v u := by
  simp [op, mul_add, input, leafWave, edge, coord, center, dir, Pi.single_eq_of_ne (G.distinct e).symm]

theorem size_input (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ)
    (u : ℝ × Plane) (hg : Good (input G L e g u)) (hc : Continuous (input G L e g u))
    (v : V → ℝ) :
    ‖op W (G.left e) (input G L e g u) v‖ₑ ≤
      ENNReal.ofReal (1 + ‖v‖) * leafSize G L e g v u ∧
    ‖diff (G.left e) (input G L e g u) v‖ₑ ≤
      ENNReal.ofReal (1 + ‖v‖) * leafSize G L e g v u := by
  rw [op_input, diff_eq hg hc, enorm_smul, Real.enorm_eq_ofReal_abs]
  simp_rw [op_input]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ‖v‖) :=
    ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right (norm_nonneg _))
  have h2 : |v (G.left e)| ≤ 1 + ‖v‖ :=
    (norm_le_pi_norm v (G.left e)).trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · exact (le_self_add.trans (le_mul_of_one_le_left' h1))
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2)
      ((enorm_integral_le_lintegral_enorm _).trans le_add_self)

private theorem four (a b c d : ℂ) :
    ‖a + b + c + d‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ := by
  exact (enorm_add_le _ _).trans (add_le_add_left ((enorm_add_le _ _).trans
    (add_le_add_left (enorm_add_le _ _) _)) _)

private theorem product (a b c : ℂ) (x y r : ℝ≥0∞) (ha : ‖a‖ₑ ≤ r * x)
    (hb : ‖b‖ₑ ≤ r * y) : ‖a * b * c‖ₑ ≤ ‖c‖ₑ * r^2 * (x * y) := by
  rw [enorm_mul, enorm_mul, sq]
  exact (mul_le_mul' (mul_le_mul' ha hb) (le_refl _)).trans_eq (by ac_rfl)

set_option maxHeartbeats 600000 in
theorem dominated {A B : Input V} {i j : V} (ha : Good A) (hc : Continuous A)
    (hb : Good B) (hd : Continuous B) (hij : i ≠ j) (hf : Free i B) (hg : Free j A)
    (k : 𝓢(V → ℝ, ℂ))
    (hi : ∀ v, (∫ t : ℝ, k (Function.update v i t)) = 0)
    (hj : ∀ v, (∫ t : ℝ, k (Function.update v j t)) = 0)
    (X Y w : (V → ℝ) → ℝ≥0∞)
    (hx : ∀ v, ‖op W i A v‖ₑ ≤ ENNReal.ofReal (1 + ‖v‖) * X v ∧
      ‖diff i A v‖ₑ ≤ ENNReal.ofReal (1 + ‖v‖) * X v)
    (hy : ∀ v, ‖op W j B v‖ₑ ≤ ENNReal.ofReal (1 + ‖v‖) * Y v ∧
      ‖diff j B v‖ₑ ≤ ENNReal.ofReal (1 + ‖v‖) * Y v)
    (hw : ∀ v, (‖k v‖ₑ + ‖(∂_{dir i} k) v‖ₑ + ‖(∂_{dir j} k) v‖ₑ +
        ‖(∂_{dir j} (∂_{dir i} k)) v‖ₑ) * ENNReal.ofReal (1 + ‖v‖) ^ 2 ≤ w v) :
    absIntegral volume (fun v => A v * B v * k v) ≤ ∫⁻ v, w v * (X v * Y v) := by
  rw [absIntegral, ite_eq_left ((ha.mul hb).integrable k)]
  change ‖J A B k‖ₑ ≤ _
  rw [expand ha hc hb hd hij hf hg k hi hj]
  have h₀ := ((ha.diff i).mul (hb.diff j)).integrable k
  have h₁ := ((ha.wave i).mul (hb.diff j)).integrable (∂_{dir i} k)
  have h₂ := ((ha.diff i).mul (hb.wave j)).integrable (∂_{dir j} k)
  have h₃ := ((ha.wave i).mul (hb.wave j)).integrable (∂_{dir j} (∂_{dir i} k))
  unfold J
  rw [← integral_add h₀ h₁, ← integral_add (h₀.fun_add h₁) h₂, ← integral_add ((h₀.fun_add h₁).fun_add h₂) h₃]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
  refine (four _ _ _ _).trans (le_trans ?_ (mul_le_mul' (hw v) (le_refl _)))
  simp only [add_mul]
  exact add_le_add (add_le_add (add_le_add
    (product _ _ _ _ _ _ (hx v).2 (hy v).2)
    (product _ _ _ _ _ _ (hx v).1 (hy v).2))
    (product _ _ _ _ _ _ (hx v).2 (hy v).1))
    (product _ _ _ _ _ _ (hx v).1 (hy v).1)

end Entangled.Green
