module

public import Entangled.PlaneModel
public import Entangled.MovePathMass

/-!
# Inactive vertices in a finite Gaussian model

If a functional ignores a coordinate then so does its first derivative.
Translation invariance of the Fréchet derivative gives this fact even
at points where a derivative is defined by the default value zero.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Transport

namespace Reference
variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

omit [DecidableEq V] in
private theorem ignore_direction {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : (V → D → ℝ) → Y) (X U : V → D → ℝ) (h : ∀ s : ℝ, E (X + s • U) = E X) :
    fderiv ℝ E X U = 0 := by
  by_cases hd : DifferentiableAt ℝ E X
  · have hc : HasDerivAt (fun s : ℝ => X + s • U) U 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const U).const_add X
    have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
    exact hh.unique (by simpa only [Function.comp_def, h] using
      (hasDerivAt_const (0:ℝ) (E X)))
  rw [fderiv_zero_of_not_differentiableAt hd]
  rfl

theorem inactive_of_ignore (R : Reference V D) (E : (V → D → ℝ) → ℝ)
    (t : ℝ) (p : V → ℝ) (r i : V)
    (h : ∀ X Y, (∀ j, j ≠ i → X j = Y j) → E X = E Y) :
    R.P E t p i = 0 ∧ R.Q E t p r i = 0 ∧ R.Q E t p i i = 0 := by
  have he (s : ℝ) : (fun X => E (X + s • R.first t p i)) = E := by
    funext X
    refine h _ _ fun j hj => ?_
    ext x
    simp [first, hj]
  have h₁ := ignore_direction (fderiv ℝ E) (R.mass t p) (R.first t p i) (fun s => by
    rw [← fderiv_comp_add_right, he])
  have h₂ := ignore_direction E (R.mass t p) (R.second t p i) (fun s => by
    refine h _ _ fun j hj => ?_
    ext x
    simp [second,hj])
  simp only [P,Q,h₁,h₂,_root_.zero_apply,mul_zero,and_self]

end Reference

namespace WindowData
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (r : V) (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (F : Functional V m)

omit [Fintype V] in
theorem data_coeff_pos {t : ℝ} (ht : 0 < t) (p : V → ℝ) (i : V) (x : Fin (m+2)) :
    0 < (D.data (t,p)).2 i x := by
  have hp := half_pos D.cutoff.1
  have hu := shiftEnvelope_bounds D.unit D.e
  have hτ := Ioc_subset_Icc_self D.cutoff
  unfold data coneData
  dsimp only
  split
  · exact hp.trans_le (endpoint_bounds n hτ hu x ht _).1
  split
  · exact hp.trans_le (endpoint_bounds n hτ (fun i j => hu j i)
      (U := Function.swap (shiftEnvelope D.U D.e)) x ht _).1
  exact D.data_pos ht p

omit [Fintype V] in
theorem model_mass_pos (hn : 0 < n) {t : ℝ} (ht : 0 < t) (p : V → ℝ)
    (i : V) (x : Fin (m+2)) :
    0 < ((D.model r β hα F).R (t,p)).mass t p i x :=
  mul_pos (div_pos (D.data_coeff_pos ht p i x) (D.data_pos ht p))
    (varianceMass_pos n m hn hα ht p i x)


omit [Fintype V] in
theorem data_mass {t : ℝ} (ht : 0 < t) (p : V → ℝ) :
    ((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p =
      (coneWeights G D.e D.U n p ht D.cutoff D.unit).massAt α := by
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  funext i a
  change ((if i = G.left D.e then W.left a
       else if i = G.right D.e then W.right a else W.mass) / W.mass) *
       varianceMass n m α t p i a =
    Atom.reweight G D.e (varianceMass n m α t p) W.left W.right W.mass i a
  by_cases hl : i = G.left D.e
  · simp [Atom.reweight, hl, G.distinct D.e, mul_comm]
  by_cases hr : i = G.right D.e
  · simp only [Atom.reweight, ite_eq_right hl, ite_eq_left hr, mul_one]
    exact mul_comm _ _
  simp only [Atom.reweight, ite_eq_right hl, ite_eq_right hr, div_self W.mass_pos.ne',
    mul_one, one_mul]

end WindowData
end Entangled.ContinuousGrid
