module

public import Entangled.WindowGraph
public import Entangled.LargeBound

/-!
# The spectral sums on the continuous parameter measure

The regularization calculation adapts GridExterior from the preceding
revision of this project. The integrated estimates below use the concrete
continuous weight of §6.1. Measurability and bounds are requested only
for the unprojected quantities.
-/
@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Atom.Triangle
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m)

def H := Real.log (2 / D.τ)
def regularization (j : ℕ) : ℝ := ((1/2)^j / 2)^2 / D.K

omit [Fintype V] [DecidableEq V] in
theorem regularization_bounds (j : ℕ) :
    0 < D.regularization j ∧ D.regularization j ≤ 1/2 ∧
    D.K * D.regularization j ≤ ((4:ℝ)^8 * (1/2)^j / 2)^2 := by
  obtain ⟨hl,hu⟩ := D.cutoff
  have hp : 0 < D.K := by unfold K; positivity
  have hk : 1 ≤ D.K := by
    unfold K
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold regularization
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · have hn : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ho : (0:ℝ) ≤ (1/2)^j := by positivity
    nlinarith
  · rw [mul_div_cancel₀ _ hp.ne']
    apply pow_le_pow_left₀ (by positivity)
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

omit [Fintype V] [DecidableEq V] in
theorem regularization_log (hH : 1 ≤ D.H) (j : ℕ) :
    D.H + Real.log (2 / D.regularization j) ≤ 6 * (D.H + j) := by
  have ht := D.cutoff.1
  have he : 2 / D.regularization j =
      (2:ℝ)^(2*j+3) * (2/D.τ)^2 := by
    unfold regularization K
    rw [Nat.mul_comm 2 j, pow_add, pow_mul, one_div, inv_pow]
    field_simp
    ring
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  change D.H + ((2 * (j:ℝ) + 3) * Real.log 2 + 2 * D.H) ≤ _
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- §3.3 for a distinguished edge outside the selected triangle. The
bound on six untruncated Hessian costs suffices at every mesh. -/
theorem exterior_from_log (a b β : ℝ) {r s t : V} (ha : Apart G D.e r s t)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (k : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (hH : 1 ≤ D.H)
    (hs : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      let f := fun u => ENNReal.ofReal (((D.graph u).exterior ha).stars δ)
      AEMeasurable f (D.law a b β) ∧
      (∫⁻ u, f u ∂D.law a b β) ≤ ENNReal.ofReal (R * (D.H + Real.log (2/δ))^k)) :
    (∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β) ≤ ENNReal.ofReal
      (32 * cap V (4^8) * (4^8) * (R * 6^k) * D.H^k * ∑' j, Entangled.Triangle.geom k j) := by
  have hi (j : ℕ) := hs _ (D.regularization_bounds j).1 (D.regularization_bounds j).2.1
  refine Local.exterior_bound _ D.graph ha hrs hrt hst (by norm_num) (by positivity)
    hH k D.regularization (fun j => (D.regularization_bounds j).1)
      (fun j => (D.regularization_bounds j).2.2) (fun j => (hi j).1) ?_
  intro j
  refine (hi j).2.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨h,h',_⟩ := D.regularization_bounds j
  have hl := Real.log_nonneg ((one_le_div h).mpr (show D.regularization j ≤ 2 by linarith))
  rw [mul_assoc R, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg
    (zero_le_one.trans hH) hl) (D.regularization_log hH j) k) hR

end Entangled.ContinuousGrid.WindowData
