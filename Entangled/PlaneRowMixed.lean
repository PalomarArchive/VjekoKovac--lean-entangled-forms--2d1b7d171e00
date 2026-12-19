module

public import Entangled.PlaneRowIntegral
public import Entangled.PlaneRowAssign
public import Entangled.PlaneColumnLocation
public import Entangled.PlaneColumnNorm

/-!
# Mixed column estimates on the actual Gaussian stars

All Gram variations use the original weights and the same variances
as the auxiliary single edges. The row mass enlargement in the word
bound costs a fixed graph constant.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Transport Column

variable {V E I J K : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {δ : ℝ} {r : V} {α : V → ℝ}
    (F : IncidentBlock G r I) (C : IncidentBlock G r J)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

omit [Fintype V] [DecidableEq V] in
include hα in
theorem op_energy (u : Parameter V) : energy (F.op (D.weights u) α D.K) ≤ starCoeff G :=
  F.energy_le _ hα (positiveScale_pos u.1)
    (cone_massAt_total G D.e D.U n _ (positiveScale_pos u.1) D.cutoff D.unit hα)
    le_rfl D.unit

omit [DecidableEq V] in
theorem mixedCoeff_nonneg (G : Graph V E) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    0 ≤ mixedCoeff G δ := by
  have hl := Real.log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  unfold mixedCoeff
  positivity

private theorem mixed_by_words (u : Parameter V) (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    {A : Matrix (Fin (m+2)) K ℝ} {z : V → K → ℝ}
    (hw : let R := (D.data (basePoint L u)).reference n α (fun j => zero_lt_one.trans_le (hα j).1)
          Words (fun x => Real.sqrt ((D.weights u).massAt α r x)) (D.assignedMatrices r α u)
            (R.Z (basePoint L u).1 (basePoint L u).2) A z)
    (hr : ∀ x, rowSq A x ≤ (2 * (starCoeff G * Real.sqrt ((D.weights u).massAt α r x))) ^ 2)
    (he : energy A ≤ starCoeff G + starCoeff G) {i j : V} (hne : i ≠ j) :
    |logPair δ A (corr A (z i * z j)) + polarization δ A (corr A (z i)) (corr A (z j))| ≤
      mixedCoeff G δ * Real.sqrt (D.assignedCost r hα δ i u * D.assignedCost r hα δ j u) := by
  have hc : 1 ≤ starCoeff G := one_le_pow₀ (by norm_num)
  have hp (x) : 0 < (D.weights u).massAt α r x := by
    have hu := D.model_mass_pos r 0 hα (fun _ _ => 0) hn (positiveScale_pos u.1)
      (center L u.2.2 + u.2.1) r x
    change 0 < ((D.data (basePoint L u)).reference n α
      (fun j => zero_lt_one.trans_le (hα j).1)).mass _ _ r x at hu
    exact (D.data_mass hα (positiveScale_pos u.1)
      (center L u.2.2 + u.2.1) ▸ hu : 0 < (D.weights u).massAt α r x)
  have hE : energy A ≤ (1 + starCoeff G + starCoeff G)^2 := by
    nlinarith only [he, hc, sq_nonneg (starCoeff G)]
  exact hw.mixed hd hc (fun x => Real.sqrt_pos.mpr (hp x))
    (fun j => D.arm_rowSq r j u hα _ (D.assignedKernel_bound r u j)) hr hd' hE hne

theorem star_mixed (β : ℝ) (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (u : Parameter V) (i j : V) (hi : i ≠ r) (hj : j ≠ r) (hne : i ≠ j) :
    |D.originalQ r hα (D.starFunctional F δ) β u i j| ≤
      mixedCoeff G δ * Real.sqrt (D.assignedCost r hα δ i u * D.assignedCost r hα δ j u) := by
  let t := positiveScale u.1
  let p := center L u.2.2 + u.2.1
  let W := D.weights u
  let R := (D.data (t,p)).reference n α (fun j => zero_lt_one.trans_le (hα j).1)
  have ht := positiveScale_pos u.1
  have hp : ∀ i x, 0 < R.mass t p i x :=
    D.model_mass_pos r β hα (D.starFunctional F δ) hn ht p
  have hm : R.mass t p = W.massAt α := D.data_mass hα ht p
  have hr : ∀ x, 0 < W.massAt α r x := by rw [← hm]; exact hp r
  have hh : R.TraceBlock t p r (D.starOperator F (D.data (t,p))) (R.columnZ t p F.other) :=
    R.traceBlock_massBlock ht hp F.other_injective F.other_ne_row _
  have hjt : R.Joint t p r (D.starOperator F (D.data (t,p))) (R.columnZ t p F.other) :=
    R.joint_block ht hp F.other_injective _
  have he := hh.Q_mixed hjt hd hi hj hne
  have hf : D.starOperator F (D.data (t,p)) (R.mass t p) = F.op W α D.K :=
    D.starOperator_data F hα ht p
  rw [hf] at he
  change |R.Q (fun X => potential δ (D.starOperator F (D.data (t,p)) X)) t p i j| ≤ _
  rw [he]
  refine D.mixed_by_words hα u hn hd hd' ?_ ?_ ((D.op_energy F hα u).trans
    (le_add_of_nonneg_right (starCoeff_pos G).le)) hne
  · have hw := R.star_words t p (W.massAt α r) (W.massAt α)
      (D.assignedKernel r u) hr F.other_injective
    simp_rw [D.assignedKernel_eq] at hw
    exact hw
  intro x
  refine (D.op_rowSq F u hα x).trans ?_
  rw [mul_pow (2:ℝ)]
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2^2)

theorem join_mixed (hdisj : ∀ i j, F.other i ≠ C.other j)
    (β : ℝ) (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (u : Parameter V) (i j : V) (hi : i ≠ r) (hj : j ≠ r) (hne : i ≠ j) :
    |D.originalQ r hα (D.joinFunctional F C δ) β u i j| ≤
      mixedCoeff G δ * Real.sqrt (D.assignedCost r hα δ i u * D.assignedCost r hα δ j u) := by
  let t := positiveScale u.1
  let p := center L u.2.2 + u.2.1
  let W := D.weights u
  let R := (D.data (t,p)).reference n α (fun j => zero_lt_one.trans_le (hα j).1)
  have ht := positiveScale_pos u.1
  have hp : ∀ i x, 0 < R.mass t p i x :=
    D.model_mass_pos r β hα (D.joinFunctional F C δ) hn ht p
  have hm : R.mass t p = W.massAt α := D.data_mass hα ht p
  have hr : ∀ x, 0 < W.massAt α r x := by rw [← hm]; exact hp r
  let S := D.starOperator F (D.data (t,p))
  let T := D.starOperator C (D.data (t,p))
  have hs : R.TraceBlock t p r S (R.columnZ t p F.other) :=
    R.traceBlock_massBlock ht hp F.other_injective F.other_ne_row _
  have ht' : R.TraceBlock t p r T (R.columnZ t p C.other) :=
    R.traceBlock_massBlock ht hp C.other_injective C.other_ne_row _
  have hjs : R.Joint t p r S (R.columnZ t p F.other) := R.joint_block ht hp F.other_injective _
  have hjt : R.Joint t p r T (R.columnZ t p C.other) := R.joint_block ht hp C.other_injective _
  have he := (hs.join ht').Q_mixed (hjs.join hjt) hd hi hj hne
  have hf : S (R.mass t p) = F.op W α D.K := D.starOperator_data F hα ht p
  have hc : T (R.mass t p) = C.op W α D.K := D.starOperator_data C hα ht p
  rw [hf,hc] at he
  change |R.Q (fun X => potential δ ((S X).fromCols (T X))) t p i j| ≤ _
  rw [he]
  refine D.mixed_by_words (A := (F.op W α D.K).fromCols (C.op W α D.K))
    (z := fun k => Sum.elim (R.columnZ t p F.other k) (R.columnZ t p C.other k))
    hα u hn hd hd' ?_ (D.join_rowSq F C u hα) ?_ hne
  · have hw := R.join_words t p (W.massAt α r) (W.massAt α)
      (D.assignedKernel r u) hr F.other_injective C.other_injective hdisj
    simp_rw [D.assignedKernel_eq] at hw
    exact hw
  exact (energy_cols ((F.op W α D.K).fromCols (C.op W α D.K))).trans_le
    (add_le_add (D.op_energy F hα u) (D.op_energy C hα u))

end Entangled.ContinuousGrid.WindowData
