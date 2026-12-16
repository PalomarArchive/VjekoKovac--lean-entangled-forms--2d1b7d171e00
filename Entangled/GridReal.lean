module

public import Entangled.Grid

/-!
# Real-valued tests suffice for the finite-grid inequality

Expand each complex input into real and imaginary parts once for the whole tree.
Do the same for the selected signs, so each summand is itself admissible at every
node. Unselected signs always stay equal to one. The coefficients in the
expansion are independent of the path.
-/

@[expose] public noncomputable section

namespace Entangled.Grid

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- The real-valued special case of `Restricted`, with exactly the same weights,
selection, levels, supports and logarithmic loss. -/
def RealTests [Nonempty E] (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
  ∀ P : Set V, Selected G P →
  ∀ w : Path V q → Digit V q → ℝ, Law G w →
  ∀ σ : Path V q → V → Fin q → ℂ, Signs P σ → (∀ t i d, (σ t i d).im = 0) →
  ∀ N k : ℕ, N ≤ k →
    let m := q^k - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      (∀ i x, (U i x).im = 0) →
      (∑ n ∈ Finset.range N, level w n [] (fun t => ‖form G σ m U t‖)) ≤
        A * restrictedCost C (fun i => (S i).card * (((m:ℝ)+1)⁻¹ ^ 2))

private def component (b : Bool) (z : ℂ) : ℂ := if b then z.im else z.re

private theorem component_real (b : Bool) (z : ℂ) : (component b z).im = 0 := by
  cases b <;> simp [component]

private theorem component_le (b : Bool) (z : ℂ) : ‖component b z‖ ≤ ‖z‖ := by
  cases b
  · simpa [component] using Complex.abs_re_le_norm z
  · simpa [component] using Complex.abs_im_le_norm z

private theorem component_cancel {D : Type} [Fintype D] (b : Bool) (f : D → ℂ)
    (hf : ∑ d, f d = 0) : ∑ d, component b (f d) = 0 := by
  cases b <;> simp [component, ← Complex.ofReal_sum, ← Complex.im_sum, ← Complex.re_sum, hf]

/-- At an inactive vertex the true branch has zero coefficient and the
false branch uses the real part. Both test functions use the real part. -/
private def phase (active b : Bool) : ℂ :=
  if b then (if active then Complex.I else 0) else 1

private theorem phase_bound {ι : Type} [Fintype ι] (active b : ι → Bool) :
    ‖∏ i, phase (active i) (b i)‖ ≤ 1 := by
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  cases ha : active i <;> cases hb : b i <;> simp [phase]

private theorem expansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (active : ι → Bool) (z : ι → ℂ) (hz : ∀ i, active i = false → (z i).im = 0) :
    ∏ i, z i = ∑ b : ι → Bool, (∏ i, phase (active i) (b i)) *
      ∏ i, component (active i && b i) (z i) := by
  let f (i : ι) (b : Bool) := phase (active i) b * component (active i && b) (z i)
  calc
    _ = ∏ i, ∑ b, f i b := by
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      cases hi : active i
      · simpa [f, hi, phase, component, hz i hi] using (Complex.re_add_im (z i)).symm
      · simpa [f, hi, phase, component, add_comm, mul_comm] using (Complex.re_add_im (z i)).symm
    _ = _ := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun _ _ => prod_mul_distrib

private def testSigns (active b : V → Bool) (σ : Path V q → V → Fin q → ℂ)
    (t : Path V q) (i : V) (d : Fin q) := component (active i && b i) (σ t i d)

omit [Fintype V] [DecidableEq V] in
private theorem signs_preserved {P : Set V} [DecidablePred (· ∈ P)]
    {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ) (b : V → Bool) :
    Signs P (testSigns (fun i => decide (i ∈ P)) b σ) := by
  refine ⟨fun t i d => (component_le _ _).trans (hs.bound t i d),
    fun t i hi => component_cancel _ _ (hs.cancel t i hi), ?_⟩
  intro t i hi d
  simp [testSigns, hi, hs.outside t i hi d, component]

private def testInput {X : Type} (b : E → Bool) (U : E → X → ℂ) (e : E) (x : X) :=
  component (b e) (U e x)

private theorem form_signs (G : Graph V E) {P : Set V} [DecidablePred (· ∈ P)]
    {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : Path V q) :
    form G σ m U t =
      ∑ b : V → Bool, (∏ i, phase (decide (i ∈ P)) (b i)) *
        form G (testSigns (fun i => decide (i ∈ P)) b σ) m U t := by
  simp only [form, mul_smul_comm, ← smul_sum]
  refine congrArg (_ • ·) ?_
  conv_rhs => simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [expansion (fun i => decide (i ∈ P)) (fun i => σ t i (d i)) ?_, mul_sum]
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro i hi
    have hi' : i ∉ P := of_decide_eq_false hi
    simp [hs.outside t i hi' (d i)]

private theorem form_inputs [DecidableEq E] (G : Graph V E)
    (σ : Path V q → V → Fin q → ℂ)
    (m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : Path V q) :
    form G σ m U t =
      ∑ b : E → Bool, (∏ e, phase true (b e)) *
        form G σ m (testInput b U) t := by
  simp only [form, mul_smul_comm, ← smul_sum]
  refine congrArg (_ • ·) ?_
  conv_rhs => simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  refine congrArg (· * _) ?_
  conv_rhs => simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [expansion (fun _ => true) (fun e => U e (a (G.left e), a (G.right e)))
    (by simp), smul_sum]
  exact sum_congr rfl fun _ _ => (mul_smul_comm _ _ _).symm

private theorem cost_split {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D]
    {w : List D → D → ℝ} (hw : ∀ t d, 0 ≤ w t d)
    (N : ℕ) (active : ι → Bool) (f : List D → ℂ) (g : (ι → Bool) → List D → ℂ)
    (hf : ∀ t, f t = ∑ b, (∏ i, phase (active i) (b i)) * g b t)
    (C : ℝ) (hg : ∀ b, (∑ n ∈ range N, level w n [] (fun t => ‖g b t‖)) ≤ C) :
    (∑ n ∈ range N, level w n [] (fun t => ‖f t‖)) ≤ 2 ^ Fintype.card ι * C := by
  have h (n : ℕ) (s : List D) : level w n s (fun t => ‖f t‖) ≤
      ∑ b, level w n s (fun t => ‖g b t‖) := by
    induction n generalizing s with
    | zero =>
      simp only [level, hf]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (phase_bound active b)
    | succ n ih =>
      simp only [level]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih _) (hw s d)
  refine (sum_le_sum fun n _ => h n []).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun b _ => hg b).trans_eq (by simp)

/-- The factor for complex inputs and signs is independent of depth, grid size,
the transition laws and the chosen set of vertices. -/
theorem real_reduction [Nonempty E] {G : Graph V E} {A C : ℝ}
    (h : RealTests G q A C) :
    Restricted G q (2 ^ (Fintype.card E + Fintype.card V) * A) C := by
  classical
  intro P hP w hw σ hs N k hNk m S hS U hU hZ
  rw [pow_add, mul_assoc, mul_assoc]
  refine cost_split hw.nonneg N (fun _ : E => true) (form G σ m U)
    (fun b => form G σ m (testInput b U)) (form_inputs G σ m U) _ ?_
  intro b
  refine cost_split hw.nonneg N (fun i => decide (i ∈ P)) (form G σ m (testInput b U))
    (fun c => form G (testSigns (fun i => decide (i ∈ P)) c σ) m (testInput b U))
    (form_signs G hs m (testInput b U)) _ ?_
  intro c
  refine h P hP w hw _ (signs_preserved hs c) (fun _ _ _ => component_real _ _)
    N k hNk S hS (testInput b U) (fun i x => (component_le _ _).trans (hU i x))
    ?_ (fun _ _ => component_real _ _)
  intro i x hx
  simp [testInput, hZ i x hx, component]

end Entangled.Grid
