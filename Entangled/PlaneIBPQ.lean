module

public import Entangled.PlaneIBPProfile

/-!
# Continuity of the frozen Hessian

The two differentiations act only on the finite mass variable.
Their joint continuity in the independent weights and masses follows
from the same local C² hypothesis as in the heat identity.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transport
open scoped Topology

namespace WeightData
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (n : ℕ)
    (α : V → ℝ) (hα : ∀ i, 0 < α i) (E : Functional V m)
    {W : WeightData V (Fin (m+2))} {t : ℝ}

theorem Q_continuousAt (hW : 0 < W.1) (ht : 0 < t) (p : V → ℝ)
    (hE : ContDiffAt ℝ 2 (Function.uncurry E) (W, (W.reference n α hα).mass t p)) (i j : V) :
    ContinuousAt (fun y : WeightData V (Fin (m+2)) × State V =>
      y.1.1 * (y.1.reference n α hα).Q (E y.1) y.2.1 y.2.2 i j) (W,t,p) := by
  let X := WeightData V (Fin (m+2)) × State V
  let Z := V → Fin (m+2) → ℝ
  let μ (y : X) := (y.1.reference n α hα).mass y.2.1 y.2.2
  have hd : ContDiffAt ℝ 1 (fun y : WeightData V (Fin (m+2)) × Z =>
      fderiv ℝ (E y.1) y.2) (W,μ (W,t,p)) :=
    ContDiffAt.fderiv (f := fun y : WeightData V (Fin (m+2)) × Z => E y.1)
      (hE.comp ((W,μ (W,t,p)), μ (W,t,p)) (f := fun z => (z.1.1,z.2)) (by fun_prop))
      contDiffAt_snd (by norm_num)
  have he : ContDiffAt ℝ 0 (fun y : X => fderiv ℝ (fderiv ℝ (E y.1)) (μ y)) (W,t,p) :=
    ContDiffAt.fderiv (f := fun y : X => fderiv ℝ (E y.1))
      (hd.comp ((W,t,p), μ (W,t,p)) (f := fun z => (z.1.1,z.2)) (by fun_prop))
      ((mass_C1 n α hα hW ht p).of_le (by norm_num)) (by norm_num)
  exact continuousAt_fst.fst.mul ((continuousAt_snd.fst.pow 2).mul
    ((he.continuousAt.clm_apply (first_C1 n α hα hW ht p j).continuousAt).clm_apply
      (first_C1 n α hα hW ht p i).continuousAt))

end WeightData

namespace WindowData

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m}

theorem data_ctsAt (D : WindowData G P L n m) {p : State V} (hp : 0 < p.1) :
    ContinuousAt D.data p := by
  have hs : {q : State V | p.1/2 ≤ q.1} ∈ 𝓝 p :=
    continuousAt_fst.eventually (le_mem_nhds (half_lt_self hp))
  exact (coneData_lipschitz n (G.left D.e) (G.right D.e) (Ioc_subset_Icc_self D.cutoff)
    (shiftEnvelope_bounds D.unit D.e) (half_pos hp)).continuousOn.continuousAt hs

namespace Admissible
variable (h : D.Admissible r β hα F)
include h

theorem Q_continuous (i j : V) :
    ContinuousOn (fun p : ScaledPoint V =>
      (D.model r β hα F).Q (point L p.1 p.2) i j) {p | 0 < p.1} := by
  intro p hp
  let q := Function.uncurry (point L)
  have hq : ContinuousAt q p := (point_C1 L).continuous.continuousAt
  have ht : 0 < (q p).1 := hp
  have hd := D.data_ctsAt (p := q p) ht
  exact ((WeightData.Q_continuousAt n α (fun i => zero_lt_one.trans_le (hα i).1) F
    (D.data_pos ht (q p).2) ht (q p).2 (h.smooth _ _ ht) i j).comp
      (f := fun x => (D.data (q x), q x)) ((hd.comp hq).prodMk hq)).continuousWithinAt

theorem weightedQ_aesm (ha : 0 < a) (b : ℝ) (i j : V) :
    AEStronglyMeasurable (fun p => (D.model r β hα F).weightedQ p i j) (scaledBase V a b) := by
  apply scaled_aesm_of_continuous ha b
  exact ((h.Q_continuous i j).mul (((shiftDensity_locallyLipschitz β).continuous.comp
    continuous_snd.snd).continuousOn)).div continuousOn_fst (fun _ hp => ne_of_gt hp)

theorem heat_aesm (ha : 0 < a) (b : ℝ) :
    AEStronglyMeasurable (D.model r β hα F).integrand (scaledBase V a b) := by
  have hm (i j : V) := (h.weightedQ_aesm ha b i j).aemeasurable
  apply AEMeasurable.aestronglyMeasurable
  exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ => hm i i).div_const 2).add
    (Finset.aemeasurable_fun_sum (Finset.univ.erase r) fun i _ =>
      Finset.aemeasurable_fun_sum ((Finset.univ.erase r).erase i) fun j _ =>
        (hm i j).const_mul ((D.model r β hα F).vel i j))

end Admissible
end WindowData
end Entangled.ContinuousGrid
