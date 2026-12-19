module

public import Entangled.PlaneRareModel
public import Entangled.MoveResolventCone
public import Entangled.MoveTraceCone

/-!
# Comparing simultaneous paths in weights and measures

The outer variable s moves only the weights. The inner variable u
perturbs the measure of vertex i in its scaled centre direction.
The product of ordinary columns has one such factor if i occurs
there and otherwise carries a zero insertion.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Spectral.MoveDual Motion Set Filter
open scoped Topology

variable {V : Type} [DecidableEq V] {n m : ℕ} (A : RareStar V (Fin (m+2)))
    {α p : V → ℝ} {t τ l : ℝ} (ht : 0 < t) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (W : Weights V (Fin (m+2)) (fun k => enlargedMass n m t (p k)) τ)

def varied (i : V) (s u : ℝ) :=
  let R := frozenReference n p hα W s
  R.mass t p + u • (t • R.first t p i)

def change (i : V) (l s u : ℝ) :=
  W.M s * A.functional l (W.M s, W.w s) (varied hα W i s u)

theorem varied_apply (i j : V) (s u : ℝ) (x : Fin (m+2)) :
    varied hα W i s u j x =
      varianceMass n m α t p j x * W.γ s j x *
        MoveDual.density (pathSlice n m p ht hα j (decide (j = i))).z u x := by
  let R := frozenReference n p hα W s
  have hm : R.mass t p j x = varianceMass n m α t p j x * W.γ s j x := mul_comm _ _
  rw [varied, Reference.mass_line _ ht, hm]
  simp only [pathSlice, MoveDual.density, decide_eq_true_eq]
  split <;> rfl

theorem varied_edge (i : V) (s u : ℝ) :
    (A.reweight (W.M s, W.w s)).S (varied hα W i s u) =
      W.normEdge A.r A.a (varianceMass n m α t p A.r) (varianceMass n m α t p A.a) A.U s
        (MoveDual.density (pathSlice n m p ht hα A.r (decide (A.r = i))).z u)
        (MoveDual.density (pathSlice n m p ht hα A.a (decide (A.a = i))).z u) := by
  ext x y
  simp only [S, reweight, Atom.matrixOf, Matrix.of_apply, varied_apply ht hα W, Weights.normEdge]

theorem varied_block (hv : ∀ j ∈ A.s, j ≠ W.a ∧ j ≠ W.b) (i : V) (s u : ℝ)
    (hm : 0 < W.M s) :
    A.C (varied hα W i s u) =
      W.normBlock A.r (varianceMass n m α t p A.r)
        (pathColumns n m α t p (fun k : A.s => k.val) (fun k => A.F k)) s
        (MoveDual.density (pathSlice n m p ht hα A.r (decide (A.r = i))).z u)
        (MoveDual.density (pathAux n m p ht hα (fun k : A.s => k.val)
          (traceIndex (fun k : A.s => k.val) i) W).z u) := by
  let R := frozenReference n p hα W s
  let v := fun k : A.s => k.val
  have ho (k : A.s) (x : Fin (m+2)) :
      R.mass t p (v k) x = varianceMass n m α t p (v k) x := by
    change W.γ s k.val x * varianceMass n m α t p k.val x = _
    rw [Weights.γ, W.other _ (hv k k.property).1 (hv k k.property).2,
      div_self hm.ne', one_mul]
  have hc : (pathAux n m p ht hα v (traceIndex v i) W).z = R.columnZ t p v i :=
    pathAux_columnZ n p ht hα W Subtype.val_injective i s
  have he (y : A.s → Fin (m+2)) :
      (∏ k : A.s, Real.sqrt (varied hα W i s u (v k) (y k))) =
        (∏ k : A.s, Real.sqrt (varianceMass n m α t p (v k) (y k))) *
          Real.sqrt (MoveDual.density (pathAux n m p ht hα v (traceIndex v i) W).z u y) := by
    rw [hc, MoveDual.density, ← R.columnZ_sqrt Subtype.val_injective i y u]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    change Real.sqrt ((R.mass t p + u • (t • R.first t p i)) (v k) (y k)) = _
    rw [R.mass_line ht, ho, Real.sqrt_mul (varianceMass_nonneg n m hα ht p _ _)]
  ext x y
  rw [C, massBlock, Weights.normBlock, pathColumns, Matrix.of_apply,
    Matrix.of_apply, Matrix.of_apply, he y, varied_apply ht hα W]
  simp only [mul_assoc]
  rfl

variable [Fintype V]

/-- At each nearby value of the weight parameter, the derivative of
the measure path equals the frozen first variation multiplied by M. -/
theorem derivative_near (i : V)
    (hs : ContDiffAt ℝ 2 (Function.uncurry (A.functional l))
      ((W.M 0,W.w 0),(frozenReference n p hα W 0).mass t p)) :
    (fun s => deriv (A.change hα W i l s) 0) =ᶠ[𝓝 (0:ℝ)]
      (fun s => W.M s * (frozenReference n p hα W s).A (A.functional l (W.M s,W.w s)) t p i) := by
  let R := frozenReference n p hα W
  let g (s : ℝ) := ((W.M s, W.w s), (R s).mass t p)
  have hc : ContinuousAt g (0:ℝ) := by
    refine (W.diffM.continuousAt.prodMk_nhds (continuousAt_pi.mpr fun k =>
      continuousAt_pi.mpr fun x => (W.diffw k x).continuousAt)).prodMk_nhds ?_
    exact continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun x =>
      (W.γ_deriv k x).continuousAt.mul continuousAt_const
  filter_upwards [hc.eventually (hs.eventually (by norm_num))] with s h
  have he : ContDiffAt ℝ 2 (A.functional l (W.M s, W.w s)) ((R s).mass t p) :=
    h.comp _ (f := fun X => ((W.M s,W.w s),X)) (by fun_prop)
  have hu : HasDerivAt (varied hα W i s) (t • (R s).first t p i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const
      (t • (R s).first t p i)).const_add ((R s).mass t p)
  have hv := (he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu
    (by simp [varied, R])
  rw [map_smul, smul_eq_mul] at hv
  exact (hv.const_mul (W.M s)).deriv

end Entangled.ContinuousGrid.RareStar
