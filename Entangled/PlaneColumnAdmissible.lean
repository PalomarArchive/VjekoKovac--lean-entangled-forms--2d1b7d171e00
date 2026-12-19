module

public import Entangled.PlaneColumnModel
public import Entangled.PlaneColumnTrace

/-!
# Admissibility of the trace-log models

Positive reference masses give simultaneous smoothness in the
independent weights and masses. The trace blocks also supply the
nonnegative pure second variations. Edges not incident to the row
introduce no dependence on the corresponding mass variable.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData

open Set Spectral Matrix Transport

variable {V E I J K : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} (A : IncidentBlock G r I) (B : IncidentBlock G r J)
    {δ t : ℝ} (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

abbrev StarInput (V : Type) (m : ℕ) :=
  WeightData V (Fin (m+2)) × (V → Fin (m+2) → ℝ)

omit [DecidableEq V] in
theorem starOperator_smooth {W : WeightData V (Fin (m+2))} {X : V → Fin (m+2) → ℝ}
    (hw : ∀ i x, 0 < W.2 i x) (hx : ∀ i x, 0 < X i x)
    (x : Fin (m+2)) (y : I → Fin (m+2)) :
    ContDiffAt ℝ 2 (fun z : StarInput V m => D.starOperator A z.1 z.2 x y) (W,X) := by
  have sq (i a) : ContDiffAt ℝ 2 (fun z : StarInput V m => Real.sqrt (z.2 i a)) (W,X) :=
    ContDiffAt.sqrt (by fun_prop) (hx i a).ne'
  have ker (j : I) : ContDiffAt ℝ 2 (fun z : StarInput V m => D.starKernel A z.1 j x (y j)) (W,X) := by
    unfold starKernel
    by_cases h : A.mark D.e = some j
    · simp only [ite_eq_left h]
      have hd : ContDiffAt ℝ 2 (fun z : StarInput V m =>
          z.1.2 r x * z.1.2 (A.other j) (y j)) (W,X) := by fun_prop
      have hh : ContDiffAt ℝ 2 (fun z : StarInput V m => z.1.1) (W,X) := by fun_prop
      exact contDiffAt_const.mul ((hh.div hd
        (mul_pos (hw r x) (hw (A.other j) (y j))).ne').div_const _)
    simp only [ite_eq_right h]
    exact contDiffAt_const
  simp only [starOperator, massBlock, Matrix.of_apply]
  exact ((sq r x).mul (contDiffAt_prod fun j _ => ker j)).mul
    (contDiffAt_prod fun j _ => sq (A.other j) (y j))

private theorem admissible_operator (r : V) (hn : 0 < n) (hd : 0 < δ)
    (F : WeightData V (Fin (m+2)) → (V → Fin (m+2) → ℝ) → Matrix (Fin (m+2)) K ℝ)
    (hs : ∀ W X, (∀ i x, 0 < W.2 i x) → (∀ i x, 0 < X i x) →
      ∀ x y, ContDiffAt ℝ 2 (fun z : StarInput V m => F z.1 z.2 x y) (W,X))
    (htb : ∀ (R : Reference V (Fin (m+2))) (t : ℝ) (p : V → ℝ), 0 < t →
      (∀ i x, 0 < R.mass t p i x) → ∀ W, ∃ d, R.TraceBlock t p r (F W) d)
    (hi : ∀ W i, i ≠ r → ¬ Joined G r i → ∀ X Y, (∀ j, j ≠ i → X j = Y j) →
      F W X = F W Y) :
    D.Admissible r β hα (fun W X => potential δ (F W X)) := by
  let E' : Functional V m := fun W X => potential δ (F W X)
  constructor
  · intro t p ht
    let T := D.model r β hα E'
    let R := T.R (t,p)
    let W := D.data (t,p)
    have h := hs W (R.mass t p) (D.data_coeff_pos ht p) (D.model_mass_pos r β hα E' hn ht p)
    apply potential_contDiffAt (F := fun z : StarInput V m => F z.1 z.2) hd
    intro x y
    simp only [Matrix.mul_apply, transpose_apply]
    exact ContDiffAt.sum fun j _ => (h x j).mul (h y j)
  · intro t p ht i
    obtain ⟨d,h⟩ := htb ((D.model r β hα E').R (t,p)) t p ht
      (D.model_mass_pos r β hα E' hn ht p) (D.data (t,p))
    exact mul_nonneg (D.data_pos ht p).le (h.Q_nonneg hd i)
  · intro t p _ i hir hj
    let T := D.model r β hα E'
    obtain ⟨hp,hq,hu⟩ := (T.R (t,p)).inactive_of_ignore (T.E (t,p)) t p r i
      (fun X Y hh => congrArg (potential δ) (hi _ i hir hj X Y hh))
    exact ⟨mul_eq_zero_of_right _ hp, mul_eq_zero_of_right _ hq, mul_eq_zero_of_right _ hu⟩

theorem admissible_star (hn : 0 < n) (hd : 0 < δ) :
    D.Admissible r β hα (D.starFunctional A δ) := by
  refine D.admissible_operator β hα r hn hd (D.starOperator A)
    (fun _ _ => D.starOperator_smooth A) ?_ (D.starOperator_ignore A)
  intro R t p ht hp W
  exact ⟨_, R.traceBlock_massBlock ht hp A.other_injective A.other_ne_row (D.starKernel A W)⟩

theorem admissible_join (hn : 0 < n) (hd : 0 < δ) :
    D.Admissible r β hα (D.joinFunctional A B δ) := by
  refine D.admissible_operator β hα r hn hd
    (fun W X => (D.starOperator A W X).fromCols (D.starOperator B W X)) ?_ ?_ ?_
  · rintro W X hw hx x (y | y)
    · exact D.starOperator_smooth A hw hx x y
    · exact D.starOperator_smooth B hw hx x y
  · intro R t p ht hp W
    exact ⟨_, (R.traceBlock_massBlock ht hp A.other_injective A.other_ne_row (D.starKernel A W)).join
      (R.traceBlock_massBlock ht hp B.other_injective B.other_ne_row (D.starKernel B W))⟩
  · intro W i hi hj X Y he
    rw [D.starOperator_ignore A W i hi hj X Y he, D.starOperator_ignore B W i hi hj X Y he]

end Entangled.ContinuousGrid.WindowData
