module

public import Entangled.MoveScalar
public import Entangled.EnlargedCells

/-!
# Scalar motion for the actual Gaussian cells

The parameter s below varies only the weights. Scale, variance parameters
and centres remain fixed, as required by the weight derivatives in §4.3.
The two inputs on γ are total mass and total variation with respect to the
enlarged reference measure. The signed insertion is controlled using a
cell moment estimate, without a pointwise upper bound on the cell score.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open MeasureTheory Finset

variable {V : Type} {m : ℕ}

private theorem scalar_measure_sum {u v w : Fin (m+2) → ℝ} {M : ℝ}
    (hu : ∀ a, |u a| ≤ 4^8 * w a) (hv : ∑ a, w a * |v a| ≤ M) :
    ∑ a, |v a * u a| ≤ 4^8 * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (4:ℝ)^8))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, ← mul_assoc, mul_comm ((4:ℝ)^8 * w a)]
  exact mul_le_mul_of_nonneg_left (hu a) (abs_nonneg _)

/-- The cell moment dominating the signed mass insertion. This includes
the outside label and is valid even if the corresponding mass is zero. -/
theorem signed_cell_le (n m : ℕ) {α t : ℝ} (ha : 1 ≤ α) (ha' : α ≤ 2) (ht : 0 < t)
    (p : ℝ) (a : Fin (m+2)) :
    |t * gaussianCellFirst (cellMeasure n m a) (α*t^2) p| ≤
      4^8 * enlargedMass n m t p a := by
  have ha0 := zero_lt_one.trans_le ha
  have hν : 0 ≤ gaussianCell (cellMeasure n m a) (α*t^2) p :=
    integral_nonneg fun x => (Heat.g_pos (by positivity) (x-p)).le
  rw [← cellDirection_mul (μ := cellMeasure n m a) Measure.restrict_le_self ha0 ht,
    abs_mul, abs_of_nonneg hν]
  refine le_trans ?_ (gaussianCell_direction_sq_grid n m ha ha' ht p a)
  apply mul_le_mul_of_nonneg_right _ hν
  set z := cellDirection (cellMeasure n m a) α t p
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z+1)], by nlinarith [sq_nonneg (z-1)]⟩

private theorem grid_factor (n m : ℕ) (t : ℝ) (p : V → ℝ) {B e : ℝ}
    {γ : ℝ → V → Fin (m+2) → ℝ} {γ' : V → Fin (m+2) → ℝ}
    (hγ : ∀ l a, HasDerivAt (fun s => γ s l a) (γ' l a) 0)
    (hγ0 : ∀ l a, 0 ≤ γ 0 l a)
    (hsize : ∀ l, ∑ a, enlargedMass n m t (p l) a * γ 0 l a ≤ B)
    (hmotion : ∀ l, ∑ a, enlargedMass n m t (p l) a * |γ' l a| ≤ B * e)
    (l : V) (q : Fin (m+2) → ℝ)
    (hq : ∀ a, |q a| ≤ 4^8 * enlargedMass n m t (p l) a) :
    ScalarFactor (4^8 * B) e (fun s a => γ s l a * q a) (fun a => γ' l a * q a) := by
  refine ⟨fun a => (hγ l a).mul_const _, ?_, ?_⟩
  · exact scalar_measure_sum (v := γ 0 l) hq
      (by simpa only [abs_of_nonneg (hγ0 l _)] using hsize l)
  · rw [mul_assoc]
    exact scalar_measure_sum hq (hmotion l)

variable [Fintype V] [DecidableEq V]

/-- At fixed scale and centres, the only motion in E and A comes from γ
and M. These are simultaneous estimates for the actual scalar potential
and its first measure variation in any vertex direction. -/
theorem scalar_grid_motion (n m : ℕ) (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ)
    (hK : ∀ a b, |K a b| ≤ 1) (α : V → ℝ) (hα : ∀ l, 1 ≤ α l) (hα' : ∀ l, α l ≤ 2)
    {t : ℝ} (ht : 0 < t) (p : V → ℝ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    {M : ℝ → ℝ} {M' : ℝ} (hM : HasDerivAt M M' 0) (h0 : 0 ≤ M 0) (hM' : |M'| ≤ M 0 * e)
    {γ : ℝ → V → Fin (m+2) → ℝ} {γ' : V → Fin (m+2) → ℝ}
    (hγ : ∀ l a, HasDerivAt (fun s => γ s l a) (γ' l a) 0)
    (hγ0 : ∀ l a, 0 ≤ γ 0 l a)
    (hsize : ∀ l, ∑ a, enlargedMass n m t (p l) a * γ 0 l a ≤ B)
    (hmotion : ∀ l, ∑ a, enlargedMass n m t (p l) a * |γ' l a| ≤ B * e) :
    let R := fun s => grid n m (γ s) α (fun l => zero_lt_one.trans_le (hα l))
    (∃ d : ℝ, HasDerivAt (fun s => M s * scalar r i K ((R s).mass t p)) d 0 ∧
      |d| ≤ 4 * (4^8 * B)^3 * M 0 * e) ∧
    (∃ d : ℝ, HasDerivAt (fun s => M s * (R s).A (scalar r i K) t p j) d 0 ∧
      |d| ≤ 12 * (4^8 * B)^3 * M 0 * e) := by
  intro R
  let ν (l : V) (a : Fin (m+2)) := gaussianCell (cellMeasure n m a) (α l * t^2) (p l)
  let dν (l : V) (a : Fin (m+2)) :=
    if l = j then t * gaussianCellFirst (cellMeasure n m a) (α l * t^2) (p l) else 0
  have hn (l : V) (a : Fin (m+2)) :
      |ν l a| ≤ 4^8 * enlargedMass n m t (p l) a := by
    have ha := zero_lt_one.trans_le (hα l)
    have hν : 0 ≤ ν l a := integral_nonneg fun x => (Heat.g_pos (by positivity) (x-p l)).le
    rw [abs_of_nonneg hν, enlargedMass_cell]
    exact gaussianCell_le_enlarged Measure.restrict_le_self (hα l) (hα' l) ht _
  have hd (l : V) (a : Fin (m+2)) :
      |dν l a| ≤ 4^8 * enlargedMass n m t (p l) a := by
    by_cases h : l = j
    · simp only [dν, ite_eq_left h]
      exact signed_cell_le n m (hα l) (hα' l) ht _ _
    · simp only [dν, ite_eq_right h, abs_zero]
      exact (abs_nonneg _).trans (hn l a)
  have hx (l : V) : ScalarFactor (4^8 * B) e (fun s => (R s).mass t p l)
      (fun a => γ' l a * ν l a) :=
    grid_factor n m t p hγ hγ0 hsize hmotion l (ν l) (hn l)
  have hy (l : V) := grid_factor n m t p hγ hγ0 hsize hmotion l (dν l) (hd l)
  refine ⟨scalar_motion r i K hK (by positivity) he hM h0 hM' hx, ?_⟩
  have hA (s : ℝ) : (R s).A (scalar r i K) t p j =
      fderiv ℝ (scalar r i K) ((R s).mass t p) (fun l a => γ s l a * dν l a) := by
    rw [A, ← smul_eq_mul, ← map_smul]
    apply congrArg
    funext l a
    by_cases h : l = j <;> simp [R, first, grid, dν, h, mul_left_comm]
  simp_rw [hA]
  exact scalar_mixed_motion r i K hK (by positivity) he hM h0 hM'
    (Y := fun s l a => γ s l a * dν l a) hx hy

end Entangled.ContinuousGrid.Reference
