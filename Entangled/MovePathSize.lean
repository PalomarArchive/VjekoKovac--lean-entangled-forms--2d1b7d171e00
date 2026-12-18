module

public import Entangled.MovePathCone
public import Entangled.MoveEdgeProjection

/-!
# The endpoint bound for the distinguished resolvent

Unlike the trace logarithm, the resolvent requires the unscaled exceptional
input. The Schur argument in §4.2 gives an L¹ bound. Multiplication by
the outer weight cancels both exceptional densities exactly, before the
projection onto the centre plane.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]

/-- The factor A accounts for the product of the auxiliary column masses. -/
theorem rare_size_scaled {l b A : ℝ} (hl : 0 ≤ l) (hb : l*b^2 ≤ 1/4) (hb' : 0 ≤ b)
    (hA : 0 < A) {S : Matrix I J ℝ} (C : Matrix I K ℝ) {r : I → ℝ} {s : J → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (hc : ∀ i, rowSq C i ≤ A * r i ^ 2)
    (hu : schurBound S b r s) :
    0 ≤ rarePotential l S C ∧ rarePotential l S C ≤
      A * (2 * b) * ∑ j, (∑ i, |S i j| * r i) * s j := by
  let c := (Real.sqrt A)⁻¹
  have he : c^2 = A⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hA.le]
  have hrow (i) : rowSq (c • C) i ≤ r i ^ 2 := by
    simp only [rowSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, he]
    exact (inv_mul_le_iff₀ hA).mpr (hc i)
  have heq : rarePotential l S (c • C) = A⁻¹ * rarePotential l S C := by
    rw [rarePotential, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hsDot_smul,
      hsDot_smul, ← mul_assoc, ← sq, he]
    rfl
  have hh := (rare_size hl hb hb' (c • C) hr hs hrow hu).2
  rw [heq, inv_mul_le_iff₀ hA, ← mul_assoc] at hh
  exact ⟨(energy_nonneg _).trans (rare_nonneg hl hb (hu.flip.op hs hr hb') C), hh⟩

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem rowSq_from_mass (C : Matrix I K ℝ) (r : I → ℝ) (a : K → ℝ)
    {A : ℝ} (ha : ∑ k, a k ^ 2 ≤ A) (hc : ∀ i k, |C i k| ≤ r i * a k) (i : I) :
    rowSq C i ≤ A * r i ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  rw [rowSq, Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  simpa only [sq_abs, mul_pow, mul_comm ((r i)^2)] using
    pow_le_pow_left₀ (abs_nonneg _) (hc i k) 2

end Entangled.Spectral

namespace Entangled.ContinuousGrid
open MeasureTheory Set Finset Matrix Spectral
open scoped ENNReal

variable {V E K : Type} [Fintype E] {n m : ℕ} {t τ l A : ℝ} {α : V → ℝ}
  (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ)

/-- Original, unweighted L¹ quantity in the projection argument. -/
def pathIntegral (α : V → ℝ) (t : ℝ) (p : V → ℝ) :=
  ∑ a, varianceMass n m α t p (G.left e) a *
    ∑ b, varianceMass n m α t p (G.right e) b * shiftEnvelope U e a b

variable (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
  (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

include hα in
theorem path_mass_cancel :
    let W := coneWeights G e U n p ht hτ hU
    let r := fun x => Real.sqrt (W.massAt α (G.left e) x)
    let s := fun y => Real.sqrt (W.massAt α (G.right e) y)
    W.mass * (∑ b, (∑ a, |W.pathMatrix α a b| * r a) * s b) ≤ pathIntegral G e U n α t p := by
  intro W r s
  simp only [pathIntegral, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  apply le_trans _ (W.path_entry hα ht a b)
  rw [ShiftWeights.pathMatrix, Atom.matrixOf, Matrix.of_apply, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hu := W.massAt_nonneg hα ht (G.left e) a
  have hv := W.massAt_nonneg hα ht (G.right e) b
  refine le_of_eq (congrArg (W.mass * ·) ?_)
  calc
    _ = r a ^ 2 * (s b ^ 2 * |W.pathKernel a b|) := by unfold r s; ring
    _ = _ := by unfold r s; rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

variable [Fintype K]

include hα in
theorem path_size_local (hn : 0 < n) (hl : 0 ≤ l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hA : 0 < A) (rev : Bool) (C : Matrix (Fin (m+2)) K ℝ) :
    let W := coneWeights G e U n p ht hτ hU
    let S := if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α
    let i := if rev then G.right e else G.left e
    (∀ x, rowSq C x ≤ A * W.massAt α i x) →
    0 ≤ rarePotential l S C ∧ W.mass * rarePotential l S C ≤
      A * (2 * 4^8) * pathIntegral G e U n α t p := by
  intro W S i hc
  let r := fun x => Real.sqrt (W.massAt α (G.left e) x)
  let s := fun y => Real.sqrt (W.massAt α (G.right e) y)
  have hr (x) : 0 < r x := Real.sqrt_pos.mpr (W.massAt_pos hn hα ht _ _)
  have hs (y) : 0 < s y := Real.sqrt_pos.mpr (W.massAt_pos hn hα ht _ _)
  have hS : schurBound (W.pathMatrix α) (4^8) r s := cone_path_schur G e U n p ht hτ hU hα
  have hh : 0 ≤ rarePotential l S C ∧ rarePotential l S C ≤
      A * (2 * 4^8) * ∑ b, (∑ a, |W.pathMatrix α a b| * r a) * s b := by
    cases rev
    · exact rare_size_scaled hl hlb (by positivity) hA C hr hs (fun x => by
        rw [show r x ^ 2 = _ from Real.sq_sqrt (W.massAt_nonneg hα ht (G.left e) x)]
        exact hc x) hS
    · have eq : (∑ b, (∑ a, |W.pathMatrix α a b| * r a) * s b) =
          ∑ a, (∑ b, |(W.pathMatrix α)ᵀ b a| * s b) * r a := by
        simp only [Finset.sum_mul, Matrix.transpose_apply]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
      rw [eq]
      exact rare_size_scaled hl hlb (by positivity) hA C hs hr (fun y => by
        rw [show s y ^ 2 = _ from Real.sq_sqrt (W.massAt_nonneg hα ht (G.right e) y)]
        exact hc y) hS.flip
  refine ⟨hh.1, (mul_le_mul_of_nonneg_left hh.2 W.mass_pos.le).trans ?_⟩
  rw [mul_left_comm W.mass]
  exact mul_le_mul_of_nonneg_left (path_mass_cancel G e U n p ht hτ hU hα) (by positivity)

include hα ht hU in
theorem path_projection (hn : 0 < n) (L : Forms V) (hL : Transverse G L) (y : V → ℝ)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) (hS : ∀ i x, x ∉ S i → U i x = 0) :
    (∫⁻ z, ENNReal.ofReal (pathIntegral G e U n α t (center L z + y))) ≤
      jac G L e * ENNReal.ofReal (areas n m S e) := by
  let F := shiftEnvelope U e
  have hz : ∀ b, F 0 b = 0 := by simp [F, shiftEnvelope, shiftInput, pad]
  have hz' : ∀ a, F a 0 = 0 := by
    intro a
    cases a using Fin.cases <;> simp [F, shiftEnvelope, shiftInput, pad]
  obtain ⟨hi,he⟩ := variance_product_projection G L hL e y n m hn ht α hα F hz hz'
  have hu : (∑ x : Fin (m+1) × Fin (m+1), F x.1.succ x.2.succ) ≤ ((S e).card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S e))
      (show ∀ x ∈ Finset.univ, x ∉ S e → F x.1.succ x.2.succ = 0 from
        fun x _ hx => by simp [F,shiftEnvelope,shiftInput,pad,hS e x hx])]
    refine (sum_le_sum (s := S e) (fun x _ => (shiftEnvelope_bounds hU e x.1.succ x.2.succ).2)).trans_eq ?_
    simp
  have hnn : ∀ᵐ z ∂volume, 0 ≤ pathIntegral G e U n α t (center L z + y) := by
    refine ae_of_all _ fun z => sum_nonneg fun a _ => mul_nonneg
      (varianceMass_nonneg n m hα ht _ _ _) (sum_nonneg fun b _ =>
        mul_nonneg (varianceMass_nonneg n m hα ht _ _ _) (norm_nonneg _))
  change Integrable (fun z => pathIntegral G e U n α t (center L z + y)) at hi
  change (∫ z, pathIntegral G e U n α t (center L z + y)) = _ at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, he, jac,
    ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu (sq_nonneg _))) _

include hα in
/-- Fixed scale and arbitrary shift. The projection preserves the support
area of the distinguished edge, with no logarithmic loss. -/
theorem path_size_bound (hn : 0 < n) (hl : 0 ≤ l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hA : 0 < A) (L : Forms V) (hL : Transverse G L) (y : V → ℝ)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) (hS : ∀ i x, x ∉ S i → U i x = 0)
    (rev : Bool) (C : Plane → Matrix (Fin (m+2)) K ℝ)
    (hc : ∀ z i, rowSq (C z) i ≤ A *
      (coneWeights G e U n (center L z + y) ht hτ hU).massAt α (if rev then G.right e else G.left e) i) :
    (∫⁻ z, ENNReal.ofReal (let W := coneWeights G e U n (center L z + y) ht hτ hU
      W.mass * rarePotential l (if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α) (C z))) ≤
      ENNReal.ofReal (A * (2*4^8)) * (jac G L e * ENNReal.ofReal (areas n m S e)) := by
  refine le_trans ?_ (mul_le_mul_right (path_projection G e U n ht hU hα hn L hL y S hS) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A * (2*4^8))]
  exact ENNReal.ofReal_le_ofReal (path_size_local G e U n (center L z + y)
    ht hτ hU hα hn hl hlb hA rev (C z) (hc z)).2

end Entangled.ContinuousGrid
