module

public import Entangled.MoveScalarRegular
public import Entangled.MoveScalarWindow

/-!
# Scalar motion for the actual cone suprema

The curves are defined by the envelope formulas on all positive scales,
independently of differentiability. They agree with the moving weights
almost everywhere, and at s = 0 they reproduce the edge test measures.
The estimates apply in particular to each of the three scaled partial
derivatives, with no speed or exceptional-set hypothesis on the input.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Motion
open scoped ENNReal

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (D : WindowData G P L n m)

/-- The time and centre components are allowed to depend on the point. -/
def massAlong {t : ℝ} (p : V → ℝ) (v : 0 < t → Velocity t) : ℝ → ℝ :=
  if ht : 0 < t then
    weightAlong (normalData n D.τ (shiftEnvelope D.U D.e)) t
      ![p (G.left D.e), p (G.right D.e)] (v ht).both
  else 0

theorem massAlong_zero {t : ℝ} (ht : 0 < t) (p : V → ℝ) (v : 0 < t → Velocity t) :
    D.massAlong p v 0 = (coneWeights G D.e D.U n p ht D.cutoff D.unit).mass := by
  simp only [massAlong, dite_eq_left ht, weightAlong, zero_mul, add_zero, zero_smul]
  rfl

variable [DecidableEq V]

/-- At every other vertex the numerator is the normalizer itself. -/
def densityAlong {t : ℝ} (p : V → ℝ) (v : 0 < t → Velocity t) :
    ℝ → V → Fin (m+2) → ℝ :=
  if ht : 0 < t then
    let u := shiftEnvelope D.U D.e
    fun s i a =>
      (if i = G.left D.e then
         weightAlong (endpointData n D.τ u a) t (fun _ => p (G.right D.e)) (v ht).left s
       else if i = G.right D.e then
         weightAlong (endpointData n D.τ (Function.swap u) a) t (fun _ => p (G.left D.e))
           (v ht).right s
       else D.massAlong p v s) / D.massAlong p v s
  else 0

/-- Agreement at the base point of the motion with the measures used
in the fixed-scale endpoint estimate. -/
theorem densityAlong_mass {t : ℝ} (ht : 0 < t) (p : V → ℝ) (v : 0 < t → Velocity t)
    (α : V → ℝ) (hα : ∀ l, 0 < α l) :
    (Reference.grid n m (D.densityAlong p v 0) α hα).mass t p =
      (coneWeights G D.e D.U n p ht D.cutoff D.unit).massAt α := by
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  funext i a
  simp only [Reference.mass, Reference.grid, densityAlong, dite_eq_left ht, D.massAlong_zero ht,
    weightAlong, zero_mul, add_zero, zero_smul]
  change ((if i = G.left D.e then W.left a
       else if i = G.right D.e then W.right a else W.mass) / W.mass) *
       varianceMass n m α t p i a =
    Atom.reweight G D.e (varianceMass n m α t p) W.left W.right W.mass i a
  by_cases hl : i = G.left D.e
  · simp [Atom.reweight, hl, G.distinct D.e, mul_comm]
  by_cases hr : i = G.right D.e
  · simp only [Atom.reweight, ite_eq_right hl, ite_eq_left hr, mul_one]
    exact mul_comm _ _
  simp only [Atom.reweight, ite_eq_right hl, ite_eq_right hr, div_self W.mass_pos.ne',
    mul_one, one_mul]

/-- A common realization for the curve and the bound on its speed. -/
theorem cone_path_ae (hL : Transverse G L) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y : V → ℝ, ∀ᵐ z ∂volume,
      ∀ v : 0 < t → Velocity t,
      ∃ W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t ((center L z + y) l)) D.τ,
      D.massAlong (center L z + y) v = W.M ∧
      D.densityAlong (center L z + y) v = W.γ ∧
      (∀ i x, W.speed i x ≤ 8) ∧
      ENNReal.ofReal (W.M 0 * W.e) ≤ ENNReal.ofReal t *
        coneMotion n D.τ (shiftEnvelope D.U D.e) t
          (L (G.left D.e) z + y (G.left D.e), L (G.right D.e) z + y (G.right D.e)) := by
  have hu := shiftEnvelope_bounds D.unit D.e
  filter_upwards [regular_shift_ae G L hL D.e n D.cutoff hu,
    ae_restrict_mem measurableSet_Ioi] with t h ht y
  filter_upwards [h y] with z hz v
  let p := center L z + y
  refine ⟨coneCurve n (G.distinct D.e) p ht D.cutoff hu hz (v ht), ?_, ?_,
    cone_speed n (G.distinct D.e) p ht D.cutoff hu hz (v ht),
    cone_motion n (G.distinct D.e) p ht D.cutoff hu hz (v ht)⟩
  · rw [massAlong, dite_eq_left (show 0 < t from ht)]
    rfl
  · simp only [densityAlong, massAlong, dite_eq_left (show 0 < t from ht)]
    rfl

/-- The two derivatives exist simultaneously almost everywhere. Their
bound holds at the same points for every scaled velocity. -/
theorem scalar_cone_ae [Fintype V] (hL : Transverse G L)
    (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (α : V → ℝ) (hα : ∀ l, α l ∈ Icc (1:ℝ) 2) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y : V → ℝ, ∀ᵐ z ∂volume,
      ∀ v : 0 < t → Velocity t,
      let p := center L z + y
      let R := fun s => Reference.grid n m (D.densityAlong p v s) α
        (fun l => zero_lt_one.trans_le (hα l).1)
      ∃ d d' : ℝ,
        HasDerivAt (fun s => D.massAlong p v s * Reference.scalar r i K ((R s).mass t p)) d 0 ∧
        HasDerivAt (fun s => D.massAlong p v s * (R s).A (Reference.scalar r i K) t p j) d' 0 ∧
        ENNReal.ofReal (|d| + |d'|) ≤ ENNReal.ofReal (16 * ((4:ℝ)^8 * 2)^3) *
          (ENNReal.ofReal t * coneMotion n D.τ (shiftEnvelope D.U D.e) t
            (p (G.left D.e), p (G.right D.e))) := by
  filter_upwards [D.cone_path_ae hL, ae_restrict_mem measurableSet_Ioi] with t h ht y
  filter_upwards [h y] with z hz v
  obtain ⟨W, hM, hγ, _, he⟩ := hz v
  dsimp only
  rw [hM, hγ]
  obtain ⟨⟨d,hd,_⟩,⟨d',hd',_⟩⟩ := W.scalar_motion r i j K hK α
    (fun l => (hα l).1) (fun l => (hα l).2) ht
  refine ⟨d, d', hd, hd', ?_⟩
  have hb := scalarMotionError_le n m r i j K hK α (fun l => (hα l).1)
    (fun l => (hα l).2) ht _ W
  simp only [scalarMotionError, hd.deriv, hd'.deriv] at hb
  exact hb.trans (mul_le_mul_right he _)

/-- The supremum over all shifts is taken inside the scale integral,
as in §6.1. The velocity can also depend on the shift.
No measurability of the shift or velocity field is needed for the
nonnegative upper estimate. -/
theorem scalar_cone_errors_sup [Fintype V] [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L)
    (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (α : V → ℝ) (hα : ∀ l, α l ∈ Icc (1:ℝ) 2)
    (v : ∀ t : ℝ, (V → ℝ) → Plane → 0 < t → Velocity t) :
    (∫⁻ t in Ioi (0:ℝ), (⨆ y : V → ℝ, ∫⁻ z, let p := center L z + y
      scalarMotionError n m r i j K α (fun l => (hα l).1)
        t p (D.massAlong p (v t y z)) (D.densityAlong p (v t y z))) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (16 * ((4:ℝ)^8 * 2)^3) *
        (8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  refine le_trans ?_ (mul_le_mul_right (D.motion_cost_le S hτ hm) _)
  refine integrate_motion_sup G L hL D.e n hn S D.U D.unit hS D.cutoff
    (fun _ y => y) (fun t y z => let p := center L z + y
      scalarMotionError n m r i j K α (fun l => (hα l).1)
        t p (D.massAlong p (v t y z)) (D.densityAlong p (v t y z))) _ ?_
  filter_upwards [D.scalar_cone_ae hL r i j K hK α hα] with t h y
  filter_upwards [h y] with z hz
  obtain ⟨d, d', hd, hd', hb⟩ := hz (v t y z)
  simp only [scalarMotionError, hd.deriv, hd'.deriv]
  exact hb

/-- Specialization to an arbitrary choice of the shift at each scale. -/
theorem scalar_cone_errors [Fintype V] [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (Y : ℝ → V → ℝ)
    (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (α : V → ℝ) (hα : ∀ l, α l ∈ Icc (1:ℝ) 2)
    (v : ∀ t : ℝ, Plane → 0 < t → Velocity t) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ z, let p := center L z + Y t
      scalarMotionError n m r i j K α (fun l => (hα l).1)
        t p (D.massAlong p (v t z)) (D.densityAlong p (v t z))) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (16 * ((4:ℝ)^8 * 2)^3) *
        (8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  refine le_trans ?_ (D.scalar_cone_errors_sup S hτ hm hn hS hL r i j K hK α hα
    (fun t _ z => v t z))
  refine lintegral_mono fun t => mul_le_mul_left ?_ _
  exact le_iSup_of_le (Y t) le_rfl

end Entangled.ContinuousGrid.WindowData
