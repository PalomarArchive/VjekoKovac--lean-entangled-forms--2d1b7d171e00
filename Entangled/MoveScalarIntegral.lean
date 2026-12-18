module

public import Entangled.MoveScalarWeights
public import Entangled.ShiftBudget

/-!
# Integrating the scalar weight derivatives

The fixed-scale linear dependence on M e becomes an integrable majorant
after dividing by the scale t. All integration is of nonnegative costs.
The estimate can be used along any shift field y(t), since the previously
proved variation estimate takes the supremum in y at each scale.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Motion
open scoped ENNReal

variable {V E : Type} {n m : ℕ} {τ : ℝ}

section Integral
variable [Fintype E]

/-- Every error controlled by a constant times the t-scaled motion of
the weights obeys this uniform all-scale estimate. The auxiliary
index can select the shift itself or a smaller family of shifts. -/
theorem integrate_motion_sup {I : Type} (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (n : ℕ) (hn : 0 < n) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0) (hτ : τ ∈ Ioc (0:ℝ) 1) (Y : ℝ → I → V → ℝ)
    (R : ℝ → I → Plane → ℝ≥0∞) (C : ℝ)
    (hR : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ i, ∀ᵐ z ∂volume,
      R t i z ≤ ENNReal.ofReal C * (ENNReal.ofReal t *
        coneMotion n τ (shiftEnvelope U e) t
          (L (G.left e) z + Y t i (G.left e), L (G.right e) z + Y t i (G.right e)))) :
    (∫⁻ t in Ioi (0:ℝ), (⨆ i : I, ∫⁻ z, R t i z) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal C * (jac G L e * (8 * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e))) := by
  refine le_trans ?_ (mul_le_mul_right (shiftMotion_global G L hL e n hn S U hU hS hτ) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hR, ae_restrict_mem measurableSet_Ioi] with t hR' ht
  have ht' : 0 < t := ht
  rw [ENNReal.iSup_mul]
  refine iSup_le fun i => le_trans ?_ (mul_le_mul_right (le_iSup _ (Y t i)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hR' i] with z hz
  refine (mul_le_mul_left hz _).trans_eq ?_
  rw [mul_assoc, mul_assoc, mul_comm _ (ENNReal.ofReal t⁻¹),
    ← mul_assoc (ENNReal.ofReal t), ← ENNReal.ofReal_mul ht'.le, mul_inv_cancel₀ ht'.ne',
    ENNReal.ofReal_one, one_mul]

/-- Every error controlled by a constant times the t-scaled motion of
the weights obeys this uniform all-scale estimate. -/
theorem integrate_motion_bound (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (n : ℕ) (hn : 0 < n) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0) (hτ : τ ∈ Ioc (0:ℝ) 1) (Y : ℝ → V → ℝ)
    (R : ℝ → Plane → ℝ≥0∞) (C : ℝ)
    (hR : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ z ∂volume,
      R t z ≤ ENNReal.ofReal C * (ENNReal.ofReal t *
        coneMotion n τ (shiftEnvelope U e) t
          (L (G.left e) z + Y t (G.left e), L (G.right e) z + Y t (G.right e)))) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ z, R t z) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal C * (jac G L e * (8 * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e))) := by
  simpa only [iSup_const] using integrate_motion_sup G L hL e n hn S U hU hS hτ
    (fun t (_ : Unit) => Y t) (fun t _ => R t) C
    (hR.mono fun _ h _ => h)

end Integral

variable [Fintype V] [DecidableEq V]

/-- The sum of both absolute errors. Only the two endpoint densities and
the common normalizer vary with s. The Gaussian data are frozen. -/
def scalarMotionError (n m : ℕ) (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ)
    (α : V → ℝ) (hα : ∀ l, 1 ≤ α l) (t : ℝ) (p : V → ℝ)
    (M : ℝ → ℝ) (γ : ℝ → V → Fin (m+2) → ℝ) : ℝ≥0∞ :=
  let R := fun s => Reference.grid n m (γ s) α (fun l => zero_lt_one.trans_le (hα l))
  ENNReal.ofReal
    (|deriv (fun s => M s * Reference.scalar r i K ((R s).mass t p)) 0| +
     |deriv (fun s => M s * (R s).A (Reference.scalar r i K) t p j) 0|)

theorem scalarMotionError_le (n m : ℕ) (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ)
    (hK : ∀ a b, |K a b| ≤ 1) (α : V → ℝ) (hα : ∀ l, 1 ≤ α l)
    (hα' : ∀ l, α l ≤ 2) {t : ℝ} (ht : 0 < t) (p : V → ℝ)
    (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) τ) :
    scalarMotionError n m r i j K α hα t p W.M W.γ ≤
      ENNReal.ofReal (16 * ((4:ℝ)^8 * 2)^3) * ENNReal.ofReal (W.M 0 * W.e) := by
  obtain ⟨⟨d,hd,bd⟩,⟨f,hf,bf⟩⟩ := W.scalar_motion r i j K hK α hα hα' ht
  simp only [scalarMotionError, hd.deriv, hf.deriv]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((add_le_add bd bf).trans_eq (by ring))

/-- The ordinary and mixed scalar errors, integrated simultaneously. The
path condition only inspects the weights where the derivatives exist. -/
theorem scalarMotion_integral [Fintype E] (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (n : ℕ) (hn : 0 < n) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0) (hτ : τ ∈ Ioc (0:ℝ) 1) (Y : ℝ → V → ℝ)
    (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (α : V → ℝ) (hα : ∀ l, 1 ≤ α l) (hα' : ∀ l, α l ≤ 2)
    (M : ℝ → Plane → ℝ → ℝ) (γ : ℝ → Plane → ℝ → V → Fin (m+2) → ℝ)
    (hpath : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ z ∂volume,
      ∃ W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t ((center L z + Y t) l)) τ,
      M t z = W.M ∧ γ t z = W.γ ∧ ENNReal.ofReal (W.M 0 * W.e) ≤ ENNReal.ofReal t *
        coneMotion n τ (shiftEnvelope U e) t
          (L (G.left e) z + Y t (G.left e), L (G.right e) z + Y t (G.right e))) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ z, scalarMotionError n m r i j K α hα t (center L z + Y t)
      (M t z) (γ t z)) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (16 * ((4:ℝ)^8 * 2)^3) *
        (jac G L e * (8 * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e))) := by
  refine integrate_motion_bound G L hL e n hn S U hU hS hτ Y _ _ ?_
  filter_upwards [hpath, ae_restrict_mem measurableSet_Ioi] with t hx ht
  filter_upwards [hx] with z hz
  obtain ⟨W,hM,hγ,he⟩ := hz
  rw [hM,hγ]
  exact (scalarMotionError_le n m r i j K hK α hα hα' ht _ W).trans
    (mul_le_mul_right he _)

end Entangled.ContinuousGrid
