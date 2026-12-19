module

public import Entangled.PlaneRareWord
public import Entangled.PlaneRareJoint
public import Entangled.PlaneRareLine
public import Entangled.PlaneColumnLog

/-!
# Mixed column derivatives of the log potential

A mixed change of measures can be evaluated by two successive changes
of columns. This identifies the polarized Hessian and the mixed Gram
term on the original cell arrays. The identities also apply to two
concatenated blocks.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Filter
open scoped Topology

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {δ : ℝ}

theorem log_column_deriv (hd : 0 < δ) (F : Matrix I J ℝ) (z d : J → ℝ) :
    HasDerivAt (fun s : ℝ => logPair δ (weightedColumns F (s • z))
      (corr (weightedColumns F (s • z)) d))
      (polarization δ F (corr F z) (corr F d) + logPair δ F (corr F (d * z))) 0 := by
  let G (s : ℝ) := weightedColumns F (s • z)
  have he (i j : I) : HasDerivAt (fun s => corr (G s) d i j) (corr F (d * z) i j) 0 := by
    have hc : HasDerivAt (fun s : ℝ => corr F d i j + s * corr F (d * z) i j)
        (corr F (d * z) i j) 0 := by
      simpa only [one_mul] using
        ((hasDerivAt_id' (0:ℝ)).mul_const (corr F (d * z) i j)).const_add (corr F d i j)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [corr_weighted_near F z d] with s hs
    rw [show G s = weightedColumns F (s • z) from rfl, hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h := logPair_hasDerivAt (F := G) (V := fun s => corr (G s) d) hd
    (gramMeasure_near F z).self_of_nhds he
  simpa only [G, zero_smul, weightedColumns_zero] using h

omit [Fintype I] [DecidableEq I] in
theorem corr_join (F : Matrix I J ℝ) (G : Matrix I K ℝ) (z : J → ℝ) (d : K → ℝ) :
    corr (F.fromCols G) (Sum.elim z d) = corr F z + corr G d := by
  ext i j
  simp only [corr_entry, Matrix.add_apply, Fintype.sum_sum_type, fromCols_apply_inl,
    fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]

omit [Fintype I] [DecidableEq I] in
theorem corr_zero (F : Matrix I J ℝ) : corr F 0 = 0 := by simp [corr]

omit [DecidableEq J] in
theorem polarization_flip (δ : ℝ) (F : Matrix I J ℝ) (U V : Matrix I I ℝ) :
    polarization δ F U V = polarization δ F V U := by
  have he : gramHessian δ F (U - V) = gramHessian δ F (V - U) := by
    simpa using hessian_smul δ (-1) F (V - U)
  rw [polarization, polarization, he, add_comm U V]

end Entangled.Spectral

namespace Entangled.ContinuousGrid.Reference
open Spectral Matrix Filter
open scoped Topology

variable {V D I J : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {R : Reference V D}
    {t δ : ℝ} {p : V → ℝ} {r : V}
    {F : (V → D → ℝ) → Matrix D I ℝ} {z : V → I → ℝ}

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem Joint.join {G : (V → D → ℝ) → Matrix D J ℝ} {d : V → J → ℝ}
    (h : R.Joint t p r F z) (h' : R.Joint t p r G d) :
    R.Joint t p r (fun X => (F X).fromCols (G X)) (fun k => Sum.elim (z k) (d k)) := by
  intro i j hi hj hne s u
  dsimp only
  rw [h i j hi hj hne, h' i j hi hj hne]
  ext a b
  cases b <;> simp [weightedColumns]

theorem TraceBlock.Q_mixed (h : R.TraceBlock t p r F z) (h' : R.Joint t p r F z)
    (hd : 0 < δ) {i j : V} (hi : i ≠ r) (hj : j ≠ r) (hne : i ≠ j) :
    let A := F (R.mass t p)
    R.Q (fun X => potential δ (F X)) t p i j =
      logPair δ A (corr A (z i * z j)) + polarization δ A (corr A (z i)) (corr A (z j)) := by
  intro A
  rw [add_comm, polarization_flip]
  refine R.plane_Q (h.contDiffAt hd) i j _ ?_ (log_column_deriv hd A (z j) (z i))
  refine Eventually.of_forall fun s => ?_
  simp_rw [h' i j hi hj hne s]
  exact potential_measure_first hd _ _

theorem TraceBlock.Q_nonneg (h : R.TraceBlock t p r F z) (hd : 0 < δ) (i : V) :
    0 ≤ R.Q (fun X => potential δ (F X)) t p i i := by
  by_cases hi : i = r
  · rw [hi, (h.A_Q_row hd).2]
    exact gramHessian_nonneg hd _ _
  rw [(h.A_Q_column hd i hi).2]
  exact gramHessian_nonneg hd _ _

end Entangled.ContinuousGrid.Reference
