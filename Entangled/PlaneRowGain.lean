module

public import Entangled.PlaneRowPath
public import Entangled.PlaneRareRow

/-!
# Resolvent removal on the actual Gaussian grid

The two terms on the right involve precisely the row Hessians of the
resolvent and of the logarithm on S/K. Both are evaluated with the new
row variance. The left side uses the original signed graph multiplier.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Matrix Set Real Finset Entangled.Resolvent

variable {V D I J : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {t δ k L b A B : ℝ} {p : V → ℝ} {r : V}

namespace Reference
variable {R : Reference V D} {F : (V → D → ℝ) → Matrix D I ℝ}
    {C : (V → D → ℝ) → Matrix D J ℝ} {z : V → I → ℝ} {w : V → J → ℝ}

omit [DecidableEq D] [DecidableEq I] [Fintype I] in
theorem TraceBlock.scale (hf : R.TraceBlock t p r F z) (a : ℝ) :
    R.TraceBlock t p r (fun X => a • F X) z where
  smooth i j := contDiffAt_const.mul (hf.smooth i j)
  row s x y := by
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hf.row]
    ring
  col i hi s x y := by
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hf.col i hi]
    ring

omit [DecidableEq J] in
theorem recover_rows (hf : R.TraceBlock t p r F z) (hc : R.TraceBlock t p r C w)
    (hk : 2 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (hlb : L * b ≤ 1/4) {μ : V → D → ℝ} {d : D → ℝ}
    (hs : RowSwitch (μ r) (R.mass t p r) d (R.Z t p r) (√2)⁻¹)
    (hF : SameColumns (μ r) (R.mass t p r) (F μ) (F (R.mass t p)))
    (hC : SameColumns (μ r) (R.mass t p r) (C μ) (C (R.mass t p)))
    (ho : opSq (F (R.mass t p)) b) (hot : opSq (F (R.mass t p))ᵀ b)
    (hA : energy (k⁻¹ • (F (R.mass t p))ᵀ : Matrix I D ℝ) ≤ A)
    (hB : energy (C (R.mass t p)) ≤ B) :
    energy ((F μ)ᵀ * diagonal d * C μ) ≤
      cosh (√2) / 2 * (∑ j ∈ range (steps k + 1), |weight (steps k) L j| *
        R.Q (fun X => rarePotential (node (steps k) L j) (F X) (C X)) t p r r) +
      tailCoeff b A B * R.Q (fun X => potential δ (k⁻¹ • F X)) t p r r := by
  rw [((hf.scale k⁻¹).A_Q_row hd).2, corr, transpose_transpose]
  refine hs.unit_recover hF hC hk hd hd' hL hL' hb ho hot hlb hA hB
    (fun l => R.Q (fun X => rarePotential l (F X) (C X)) t p r r) ?_
  intro l hl hu
  rw [← Matrix.mul_assoc]
  exact R.Q_rare_row hf hc hl.le ((mul_le_mul_of_nonneg_right hu hb).trans hlb) hot

end Reference

variable {E : Type} [Fintype E] {G : Graph V E} {e : E}
    {m n : ℕ} {τ : ℝ} {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    {P : Set V}

/-- Unscaled distinguished edge in either orientation, with a product
of auxiliary arms. In the graph application these arms are ordinary.
I may be empty, in which case the auxiliary kernel is one. -/
theorem cone_recover_rows (G : Graph V E) (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hn : 0 < n) (rev : Bool)
    (A : IncidentBlock G (if rev then G.right e else G.left e) I)
    (hr : (if rev then G.right e else G.left e) ∈ P)
    (hk : 2 ≤ k) (hK : 4/τ^2 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hL : 0 < L) (hL' : L ≤ 1) (hlb : L * (4^8)^2 ≤ 1/4) :
    let W := coneWeights G e U n p ht hτ hU
    let r := if rev then G.right e else G.left e
    let R := W.rowReference r
    let F := W.pathOp rev
    let C := A.heatOp W k
    energy ((F W.μ)ᵀ * diagonal (unitShiftMask n m P t (p r) r) * C W.μ) ≤
      cosh (√2) / 2 * (∑ j ∈ range (steps k + 1), |weight (steps k) L j| *
        R.Q (fun X => rarePotential (node (steps k) L j) (F X) (C X)) t p r r) +
      tailCoeff ((4^8)^2) ((4^8)^2) (starCoeff G) *
        R.Q (fun X => potential δ (k⁻¹ • F X)) t p r r := by
  intro W r R F C
  have ha := rowVariance_mem r
  have hm := cone_massAt_total G e U n p ht hτ hU ha
  have h := pathOp_estimates G e U n p ht hτ hU hn ha rev
  have hf := R.trace_edge ht (W.rowReference_pos hn ht r)
    (ShiftWeights.path_ne G e rev) (W.pathOriented rev)
  refine Reference.recover_rows (μ := W.μ) hf (A.heatOp_trace W k hn ht)
    hk hd hd' hL hL' (by positivity) hlb ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [show R.mass t p = W.massAt (rowVariance r) from W.rowReference_mass r]
  · exact W.unit_switch ht hr
  · exact W.path_same rev
  · exact A.heatOp_same W k
  · exact h.1
  · exact h.2
  · exact W.path_scaled_size rev hK ha ht hU hm
  · exact A.energy_le W ha ht hm hK hU

end Entangled.ContinuousGrid
