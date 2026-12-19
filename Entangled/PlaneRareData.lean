module

public import Entangled.PlaneRareStar
public import Entangled.PlaneColumnInactive
public import Entangled.PlaneRowPath

/-!
# Resolvent stars as joint functions of weights and masses

Input kernels are frozen in the measure argument. The distinguished
edge includes the factor m / (wᵣ wₐ), in either orientation.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Spectral Matrix Filter
open scoped Topology

variable {V D : Type} (A : RareStar V D)

def reweight (W : WeightData V D) : RareStar V D :=
  { A with U := fun x y => A.U x y * (W.1 / (W.2 A.r x * W.2 A.a y)) }

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {l t : ℝ} {R : Reference V D} {p : V → ℝ}

def functional (l : ℝ) (W : WeightData V D) (X : V → D → ℝ) :=
  (A.reweight W).E l X

theorem smooth_joint {W : WeightData V D} {X : V → D → ℝ}
    (hw : ∀ i x, 0 < W.2 i x) (hm : ∀ i x, 0 < X i x)
    (hs : small l ((A.reweight W).S X)) :
    ContDiffAt ℝ 2 (Function.uncurry (A.functional l)) (W,X) := by
  have hc (i : V) (x : D) : ContDiffAt ℝ 2 (fun y : WeightData V D × (V → D → ℝ) => Real.sqrt (y.2 i x)) (W,X) :=
    ContDiffAt.sqrt (by fun_prop) (hm i x).ne'
  refine PlaneRare.smooth (l := l) (x := (W,X)) (F := fun y : WeightData V D × (V → D → ℝ) => (A.reweight y.1).S y.2)
    (C := fun y : WeightData V D × (V → D → ℝ) => A.C y.2) ?_ ?_ (PlaneRare.unit_of_small hs)
  · intro x y
    have hu : ContDiffAt ℝ 2 (fun z : WeightData V D × (V → D → ℝ) => z.1.1 / (z.1.2 A.r x * z.1.2 A.a y)) (W,X) :=
      ContDiffAt.div (by fun_prop) (by fun_prop)
        (mul_pos (hw _ _) (hw _ _)).ne'
    exact ((hc A.r x).mul (contDiffAt_const.mul hu)).mul (hc A.a y)
  · intro x y
    simp only [C, massBlock, Matrix.of_apply]
    exact ((hc A.r x).mul contDiffAt_const).mul
      (contDiffAt_prod fun k _ => hc k.val (y k))

omit [Fintype V] in
theorem E_eq_of_same (l : ℝ) {X Y : V → D → ℝ}
    (hr : X A.r = Y A.r) (ha : X A.a = Y A.a) (hc : ∀ i ∈ A.s, X i = Y i) :
    A.E l X = A.E l Y := by
  have he : (fun k : A.s => X k.val) = (fun k : A.s => Y k.val) :=
    funext fun k => hc _ k.property
  unfold E S C
  rw [hr, ha, he]

theorem inactive (R : Reference V D) (t : ℝ) (p : V → ℝ) (l : ℝ) (i : V)
    (hi : i ≠ A.r) (ha : i ≠ A.a) (hc : i ∉ A.s) :
    R.P (A.E l) t p i = 0 ∧ R.Q (A.E l) t p A.r i = 0 ∧ R.Q (A.E l) t p i i = 0 :=
  R.inactive_of_ignore _ _ _ _ _ (fun _ _ h => A.E_eq_of_same l (h _ hi.symm) (h _ ha.symm)
    (fun j hj => h j (fun e => hc (e ▸ hj))))

end Entangled.ContinuousGrid.RareStar
