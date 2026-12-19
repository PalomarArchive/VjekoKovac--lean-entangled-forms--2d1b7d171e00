module

public import Entangled.PlaneRareColumn
public import Entangled.PlaneRareJoint
public import Entangled.PlaneRareWord

/-!
# Mixed column Hessian of the distinguished functional

Differentiate first in an ordinary measure. A second ordinary column
differentiates only the product Gram matrix. An exceptional second
column differentiates the resolvent and produces the sandwich R U R.
The common formula handles zero directions too.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Spectral Spectral.PlaneRare Spectral.MoveDual Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {V D J K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] (R : Reference V D)
    {t l : ℝ} {p : V → ℝ} {r : V}
    {S : (V → D → ℝ) → Matrix D J ℝ} {C : (V → D → ℝ) → Matrix D K ℝ}
    {z : V → J → ℝ} {w : V → K → ℝ}

theorem Q_rare_mixed (hs : R.TraceBlock t p r S z) (hc : R.TraceBlock t p r C w)
    (js : R.Joint t p r S z) (jc : R.Joint t p r C w)
    (hl : small l (S (R.mass t p))) (i j : V) (hi : i ≠ r) (hj : j ≠ r)
    (hne : i ≠ j) (hz : z i = 0) :
    let M := R.mass t p
    let U := corr (S M) (z j)
    R.Q (fun X => rarePotential l (S X) (C X)) t p i j =
      hsDot (corr (C M) (w i * w j)) (resProduct l (S M)) +
      hsDot (corr (C M) (w i)) (res l (S M) * U * res l (S M)) := by
  intro M U
  let G := gramAt (S M) U
  let Y := corr (C M) (w i)
  let W := corr (C M) (w i * w j)
  let d := fun s : ℝ => hsDot (Y + s • W) (PlaneRare.P l (G s))
  refine R.plane_Q (R.rare_smooth hs hc hl) i j d ?_ ?_
  · filter_upwards [gramAt_unit hl U, gram_line (S M) (z j),
      corr_weighted_near (C M) (w j) (w i)] with s h₁ h₂ h₃
    let T := weightedColumns (S M) (s • z j)
    let B := weightedColumns (C M) (s • w j)
    have hT : T * Tᵀ = G s := h₂
    have hu : IsUnit (1 - l • (T * Tᵀ)) := by rw [hT]; exact h₁
    have hp : resProduct l T = PlaneRare.P l (G s) := by
      rw [← hT, P_gram hu]
    have hd : HasDerivAt (fun u : ℝ => rarePotential l T B + u * d s) (d s) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d s)).const_add (rarePotential l T B)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [gram_line B (w i)] with u h
    rw [js i j hi hj hne s u, jc i j hi hj hne s u, hz, smul_zero]
    change rarePotential l (weightedColumns T 0) (weightedColumns B (u • w i)) = _
    have hb : corr B (w i) = Y + s • W := h₃
    rw [show weightedColumns T 0 = T by simp [weightedColumns], rarePotential, h,
      hsDot_add, hsDot_smul, hb]
    change rarePotential l T B + u * hsDot (Y + s • W) (resProduct l T) = _
    rw [hp]
  · have hy : HasDerivAt (fun s : ℝ => Y + s • W) W 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const W).const_add Y
    have hq := dot hy (P_deriv (gramAt_deriv (S M) U 0) (gramAt_unit hl U).self_of_nhds)
    rw [zero_smul, add_zero, show gramAt (S M) U 0 = S M * (S M)ᵀ by simp [gramAt],
      R_gram (unit_of_small hl), P_gram (unit_of_small hl)] at hq
    exact hq

end Entangled.ContinuousGrid.Reference
