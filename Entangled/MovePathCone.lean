module

public import Entangled.MovePathMass

/-!
# Resolvent path estimates with the cone weights of §6.1

The signed Schur bounds in this module apply to the actual standardized
Gaussian variables after averaging over each cell. The same smallness
threshold applies to either orientation of the distinguished edge.
-/
@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Finset Matrix Spectral

variable {V E D K : Type} [Fintype D] {n m : ℕ} {t τ l : ℝ} {α p : V → ℝ}

private theorem normalized_row (u v : D → ℝ) (F : D → D → ℝ) (hv : ∀ a, 0 ≤ v a)
    (w : D → ℝ) {B : ℝ} (h : ∀ x, ∑ y, |F x y| * (w y * v y) ≤ B) (x : D) :
    (∑ y, |Atom.matrixOf u v F x y| * (w y * Real.sqrt (v y))) ≤ B * Real.sqrt (u x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x) (Real.sqrt_nonneg _))
  rw [Finset.sum_mul]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Atom.matrixOf, Matrix.of_apply, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ = |F x y| * (w y * (Real.sqrt (v y))^2) * Real.sqrt (u x) := by ring
    _ = _ := by rw [Real.sq_sqrt (hv y)]

private theorem normalized_col (u v : D → ℝ) (F : D → D → ℝ) (hu : ∀ a, 0 ≤ u a)
    (w : D → ℝ) {B : ℝ} (h : ∀ y, ∑ x, |F x y| * (w x * u x) ≤ B) (y : D) :
    (∑ x, |Atom.matrixOf u v F x y| * (w x * Real.sqrt (u x))) ≤ B * Real.sqrt (v y) := by
  have he (x : D) : Atom.matrixOf u v F x y = Atom.matrixOf v u (Function.swap F) y x := by
    simp only [Atom.matrixOf, Matrix.of_apply, Function.swap]
    ring
  simp_rw [he]
  exact normalized_row _ _ _ hu w h y

/-- Admissible measure insertions are controlled by the enlarged cell mass.
This accommodates a zero insertion on any inactive vertex. -/
def AllowedInsertion (n m : ℕ) (α : V → ℝ) (t : ℝ) (p : V → ℝ)
    (i : V) (z : Fin (m+2) → ℝ) : Prop :=
  ∀ x, |z x| * varianceMass n m α t p i x ≤ 4^8 * enlargedMass n m t (p i) x

theorem insertion_direction (n m : ℕ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (p : V → ℝ) (i : V) :
    AllowedInsertion n m α t p i (fun x => cellDirection (cellMeasure n m x) (α i) t (p i)) :=
  direction_mass_le n m hα ht p i

theorem insertion_zero (n m : ℕ) (ht : 0 < t) (p : V → ℝ) (i : V) :
    AllowedInsertion n m α t p i (fun _ => 0) := by
  intro x
  rw [abs_zero, zero_mul]
  exact mul_nonneg (by positivity) (enlargedMass_nonneg n m ht _ _)

variable [Fintype E] (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
  (n : ℕ) (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
  (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

include hα in
theorem cone_path_schur :
    let W := coneWeights G e U n p ht hτ hU
    schurBound (W.pathMatrix α) (4^8)
      (fun x => Real.sqrt (W.massAt α (G.left e) x))
      (fun y => Real.sqrt (W.massAt α (G.right e) y)) := by
  intro W
  have hr := cone_path_row G e U n p ht hτ hU hα (fun _ => 1)
    (fun _ => zero_le_one) (fun y => by rw [one_mul]; exact varianceMass_le_enlarged n m hα ht p (G.right e) y)
  have hc := cone_path_col G e U n p ht hτ hU hα (fun _ => 1)
    (fun _ => zero_le_one) (fun x => by rw [one_mul]; exact varianceMass_le_enlarged n m hα ht p (G.left e) x)
  constructor
  · intro x
    simpa only [one_mul, ShiftWeights.pathMatrix] using normalized_row _ _ W.pathKernel (W.massAt_nonneg hα ht _)
      (fun _ => 1) hr x
  · intro y
    simpa only [one_mul, ShiftWeights.pathMatrix] using normalized_col _ _ W.pathKernel (W.massAt_nonneg hα ht _)
      (fun _ => 1) hc y

include hα in
theorem cone_path_insertions {z v : Fin (m+2) → ℝ}
    (hz : AllowedInsertion n m α t p (G.left e) z)
    (hv : AllowedInsertion n m α t p (G.right e) v) :
    let W := coneWeights G e U n p ht hτ hU
    let r := fun x => Real.sqrt (W.massAt α (G.left e) x)
    let s := fun y => Real.sqrt (W.massAt α (G.right e) y)
    (∀ y, ∑ x, |W.pathMatrix α x y| * (|z x| * r x) ≤ 4^8 * s y) ∧
    (∀ x, ∑ y, |W.pathMatrix α x y| * (|v y| * s y) ≤ 4^8 * r x) := by
  intro W r s
  have hr := cone_path_row G e U n p ht hτ hU hα _ (fun y => abs_nonneg (v y)) hv
  have hc := cone_path_col G e U n p ht hτ hU hα _ (fun x => abs_nonneg (z x)) hz
  exact ⟨normalized_col _ _ W.pathKernel (W.massAt_nonneg hα ht _) _ hc,
    normalized_row _ _ W.pathKernel (W.massAt_nonneg hα ht _) _ hr⟩

include hα in
theorem cone_path_move (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    {z v : Fin (m+2) → ℝ} (hz : AllowedInsertion n m α t p (G.left e) z)
    (hv : AllowedInsertion n m α t p (G.right e) v) :
    let W := coneWeights G e U n p ht hτ hU
    let S := W.pathMatrix α
    let r := fun x => Real.sqrt (W.massAt α (G.left e) x)
    let s := fun y => Real.sqrt (W.massAt α (G.right e) y)
    small l S ∧ small l Sᵀ ∧
    ∀ (a : K → ℝ), (∀ k, 0 ≤ a k) →
      (∀ C : Matrix (Fin (m+2)) K ℝ, (∀ i k, |C i k| ≤ r i * a k) →
        MovePath l S C z v r s a (16 * (4^8)^2)) ∧
      (∀ C : Matrix (Fin (m+2)) K ℝ, (∀ i k, |C i k| ≤ s i * a k) →
        MovePath l Sᵀ C v z s r a (16 * (4^8)^2)) := by
  intro W S r s
  have hr (x) : 0 < r x := Real.sqrt_pos.mpr (W.massAt_pos hn hα ht _ _)
  have hs (y) : 0 < s y := Real.sqrt_pos.mpr (W.massAt_pos hn hα ht _ _)
  have hS : schurBound S (4^8) r s := cone_path_schur G e U n p ht hτ hU hα
  have hi := cone_path_insertions G e U n p ht hτ hU hα hz hv
  refine ⟨small_of_op (hS.flip.op hs hr (by positivity)) hl.le hlb,
    small_of_op (hS.flip.flip.op hr hs (by positivity)) hl.le hlb,?_⟩
  intro a ha
  exact ⟨fun _ hC => move_path_bound (by norm_num) hl hlb hr hs ha hC hS hi.1 hi.2,
    fun _ hC => move_path_bound (by norm_num) hl hlb hs hr ha hC hS.flip hi.2 hi.1⟩

end Entangled.ContinuousGrid
