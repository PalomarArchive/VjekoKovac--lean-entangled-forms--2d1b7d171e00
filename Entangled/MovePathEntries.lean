module

public import Entangled.MoveEdgeCurve
public import Entangled.MovePathMotion
public import Entangled.MoveResolventEntries

/-!
# Identifying the normalized matrices of a distinguished star

The input table is padded and read in the chosen orientation. A
nonexceptional auxiliary arm has its original Gaussian column measure.
Only the two exceptional endpoints enter the nonconstant density ratios.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Matrix Spectral

variable {V E J : Type} [Fintype E] [DecidableEq V] [Fintype J]
    {m : ℕ} {t τ : ℝ} (G : Graph V E) (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ)
    (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t)

theorem pathMatrix_eq_normEdge (α : V → ℝ) (rev : Bool) :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    let W := coneWeights G e U n p ht hτ hU
    let i := if rev then G.right e else G.left e
    let j := if rev then G.left e else G.right e
    let T := fun x y => (shiftInput U e (if rev then (y,x) else (x,y))).re
    (if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α) =
      X.normEdge i j (varianceMass n m α t p i) (varianceMass n m α t p j) T 0 1 1 := by
  intro X W i j T
  have hm : X.M 0 = W.mass := coneCurve_mass G e U n p ht hτ hU h d
  have hl (a) : X.w 0 (G.left e) a = W.left a := by
    simp only [X, W, coneCurve, ite_true, weightAlong, zero_mul, add_zero, zero_smul,
      coneWeights, endpoint]
  have hr (a) : X.w 0 (G.right e) a = W.right a := by
    simp only [X, W, coneCurve, ite_eq_right (G.distinct e).symm, ite_true, weightAlong,
      zero_mul, add_zero, zero_smul, coneWeights, endpoint]
  have hμ (r x) : varianceMass n m α t p r x * X.γ 0 r x = W.massAt α r x :=
    coneCurve_massAt G e U n p ht hτ hU h d α r x
  have he (x y) : W.pathKernel x y =
      (shiftInput U e (x,y)).re * (W.mass / (W.left x * W.right y)) := by
    simp only [ShiftWeights.pathKernel, ShiftWeights.F, Atom.change, ite_true, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ext x y
  cases rev <;> simp only [i, j, T, Bool.false_eq_true, ite_false, ite_true, Weights.normEdge,
    ShiftWeights.pathMatrix, Matrix.transpose_apply, Atom.matrixOf, Matrix.of_apply, Pi.one_apply,
    mul_one, hm, hl, hr, hμ, he]
  ring

/-- Auxiliary matrix carrying only the ordinary column normalizations. -/
def pathColumns (n m : ℕ) (α : V → ℝ) (t : ℝ) (p : V → ℝ) (v : J → V)
    (F : J → Fin (m+2) → Fin (m+2) → ℝ) : Matrix (Fin (m+2)) (J → Fin (m+2)) ℝ :=
  Matrix.of fun x y => (∏ k, F k x (y k)) * ∏ k, Real.sqrt (varianceMass n m α t p (v k) (y k))

theorem massBlock_eq_normBlock (α : V → ℝ) (i : V) (v : J → V)
    (hv : ∀ k, v k ≠ G.left e ∧ v k ≠ G.right e)
    (F : J → Fin (m+2) → Fin (m+2) → ℝ) :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    let W := coneWeights G e U n p ht hτ hU
    massBlock (W.massAt α i) (fun k => W.massAt α (v k)) F =
      X.normBlock i (varianceMass n m α t p i) (pathColumns n m α t p v F) 0 1 1 := by
  intro X W
  have hμ (x) : varianceMass n m α t p i x * X.γ 0 i x = W.massAt α i x :=
    coneCurve_massAt G e U n p ht hτ hU h d α i x
  have he (k y) : W.massAt α (v k) y = varianceMass n m α t p (v k) y :=
    Atom.reweight_other _ _ _ _ _ _ (hv k).1 (hv k).2 y
  ext x y
  simp only [massBlock, Weights.normBlock, Matrix.of_apply, Pi.one_apply, pathColumns, he, hμ,
    mul_one, Real.sqrt_one, mul_assoc]

namespace IncidentBlock

variable {G} {r : V} (A : IncidentBlock G r J)

omit [Fintype J] [DecidableEq V] in
/-- Graph simplicity ensures that the other columns really are ordinary. -/
theorem ordinary_vertices (hr : r = G.left e ∨ r = G.right e) (hm : A.mark e = none)
    (k : J) : A.other k ≠ G.left e ∧ A.other k ≠ G.right e := by
  have hn : A.edge k ≠ e := fun he => by
    have hh := (A.mark_eq_some e k).mpr he
    rw [hm] at hh
    contradiction
  rcases hr with hr | hr
  · refine ⟨hr ▸ A.other_ne_row k, fun hk => hn (G.simple ?_)⟩
    exact (A.endpoints k).trans (by rw [hk, hr])
  · refine ⟨fun hk => hn (G.simple ?_), hr ▸ A.other_ne_row k⟩
    exact (A.endpoints k).trans (by rw [hk, hr, Set.pair_comm])

theorem op_eq_normBlock [DecidableEq J] (hr : r = G.left e ∨ r = G.right e)
    (hm : A.mark e = none) (α : V → ℝ) :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    let W := coneWeights G e U n p ht hτ hU
    A.op W α (4 / τ^2) = X.normBlock r (varianceMass n m α t p r)
      (pathColumns n m α t p A.other (A.raw U)) 0 1 1 := by
  intro X W
  have hk : A.kernel W (4 / τ^2) = A.raw U := by
    funext j x y
    simpa only [hm, reduceCtorEq, ite_false, mul_one]
      using A.kernel_coneCurve e U n p ht hτ hU h d j x y
  rw [op, hk]
  exact massBlock_eq_normBlock G e U n p ht hτ hU h d α r A.other
    (A.ordinary_vertices e hr hm) (A.raw U)

end IncidentBlock
end Entangled.ContinuousGrid
