module

public import Entangled.ScalarMatching
public import Entangled.Maximal

@[expose] public section

/-!
# A third edge of minimal support

When the two cancellation factors belong to edges distinct from the edge
of smallest support, use a running maximum W of its conditional density u.
The compensator W − c − u log(W/c) controls the increase of this maximum.
The two selected energies have the same weight W.
-/

noncomputable section
namespace Entangled
open Finset Real

variable {D : Type*}

private def running (u : List D → ℝ) (c : ℝ) : List D → ℝ
  | [] => max c (u [])
  | d :: t => max (running u c t) (u (d :: t))

private theorem run_dom (u : List D → ℝ) (c : ℝ) (t : List D) : u t ≤ running u c t := by
  cases t <;> rw [running] <;> exact le_max_right _ _

private theorem run_lo (u : List D → ℝ) (c : ℝ) (t : List D) : c ≤ running u c t := by
  induction t with
  | nil => rw [running]; exact le_max_left _ _
  | cons _ _ ih => rw [running]; exact ih.trans (le_max_left _ _)

private theorem run_hi (u : List D → ℝ) (hu : ∀ t, u t ≤ 1) {c : ℝ} (hc : c ≤ 1)
    (t : List D) : running u c t ≤ 1 := by
  induction t with
  | nil => rw [running]; exact max_le hc (hu _)
  | cons _ _ ih => rw [running]; exact max_le ih (hu _)

private def wide (c W u : ℝ) (a b : ℂ) : ℝ :=
  W * (‖a‖^2 + ‖b‖^2) - 2 * (W - c) + 2 * (log W - log c) * u

private theorem wide_step {c W u : ℝ} (a b : ℂ) (hW : 0 < W) :
    W * (‖a‖^2 + ‖b‖^2) - 2 * (W-c) + 2 * (log W - log c) * u ≤
      wide c (max W u) u a b := by
  have hc := Maximal.log_cost hW (le_max_left W u)
    (c := u) (fun h ↦ le_of_eq (max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le))
  unfold wide
  linarith only [hc, mul_le_mul_of_nonneg_right (le_max_left W u)
    (add_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖))]

private theorem wide_upper {c W u v z : ℝ} {a b : ℂ}
    (hc : 0 < c) (hW : c ≤ W) (hW1 : W ≤ 1)
    (hu : 0 ≤ u) (ha : ‖a‖ ≤ v) (hb : ‖b‖ ≤ z) (hv : v ≤ 1) (hz : z ≤ 1) :
    wide c W u a b ≤ 2 * log (4/c) * u + c * v + c * z := by
  have h₁ : ‖a‖^2 ≤ v := by nlinarith [norm_nonneg a]
  have h₂ : ‖b‖^2 ≤ z := by nlinarith [norm_nonneg b]
  have hlog : log W - log c ≤ log (4/c) := by
    rw [Real.log_div (by norm_num) hc.ne']
    linarith [Real.log_le_log (hc.trans_le hW) (by linarith : W ≤ 4)]
  unfold wide
  linarith only [mul_le_mul_of_nonneg_right hlog hu,
    mul_le_mul_of_nonneg_left (show ‖a‖^2 + ‖b‖^2 ≤ 2 by linarith) (sub_nonneg.mpr hW),
    mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le]

/-- Joint weighted variance estimate. The two variances are both charged
to the running maximum of u. No upper bound on single-step growth is needed. -/
theorem wide_tree [Fintype D] (w : List D → D → ℝ) (hw : ∀ t d, 0 ≤ w t d)
    (hp : ∀ t, ∑ d, w t d = 1)
    (u v z : List D → ℝ) (a b : List D → ℂ) (r : List D → ℝ)
    (ha : ∀ t, ‖a t‖ ≤ v t) (hb : ∀ t, ‖b t‖ ≤ z t)
    (hu₀ : ∀ t, 0 ≤ u t) (hu : ∀ t, u t ≤ 1) (hv : ∀ t, v t ≤ 1) (hz : ∀ t, z t ≤ 1)
    (hmu : ∀ t, ∑ d, w t d * u (d :: t) = u t)
    (hmv : ∀ t, ∑ d, w t d * v (d :: t) = v t)
    (hmz : ∀ t, ∑ d, w t d * z (d :: t) = z t)
    (hma : ∀ t, ∑ d, w t d • a (d :: t) = a t)
    (hmb : ∀ t, ∑ d, w t d • b (d :: t) = b t)
    (hr : ∀ t, r t ≤ u t * ((∑ d, w t d * ‖a (d :: t) - a t‖^2) +
      (∑ d, w t d * ‖b (d :: t) - b t‖^2)))
    (N : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∑ n ∈ range N, level w n [] r ≤
      2 * log (4/c) * u [] + c * v [] + c * z [] := by
  let W := running u c
  let Ψ (t : List D) := wide c (W t) (u t) (a t) (b t)
  have he (f : List D → ℝ) (h : ∀ t, ∑ d, w t d * f (d :: t) = f t) :
      level w N [] f = f [] := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [level_last]
      simp_rw [h]
      exact ih
  have h₀ : 0 ≤ Ψ [] := by
    have H := wide_step (c := c) (u := u []) (a []) (b []) hc
    simp only [sub_self, mul_zero, zero_mul, sub_zero, add_zero] at H
    exact (by positivity : 0 ≤ c * (‖a []‖^2 + ‖b []‖^2)).trans H
  have hstep (t : List D) : r t ≤ (∑ d, w t d * Ψ (d :: t)) - Ψ t := by
    let j (d : D) := W t * (‖a (d :: t)‖^2 + ‖b (d :: t)‖^2) - 2 * (W t-c) +
      2 * (log (W t) - log c) * u (d :: t)
    have hW := hc.trans_le (run_lo u c t)
    have hcost : ∑ d, w t d * j d ≤ ∑ d, w t d * Ψ (d :: t) :=
      sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
        (wide_step (c := c) (u := u (d :: t)) (a (d :: t)) (b (d :: t)) hW) (hw t d)
    refine (hr t).trans (le_trans ?_ (sub_le_sub_right hcost (Ψ t)))
    refine (mul_le_mul_of_nonneg_right (run_dom u c t)
      (add_nonneg (sum_nonneg fun d _ ↦ mul_nonneg (hw t d) (sq_nonneg _))
        (sum_nonneg fun d _ ↦ mul_nonneg (hw t d) (sq_nonneg _)))).trans_eq ?_
    rw [variance_identity _ (hp t) _ _ (hma t), variance_identity _ (hp t) _ _ (hmb t)]
    unfold j Ψ wide
    simp only [mul_add (w t _), mul_sub (w t _), mul_left_comm (w t _) (W t),
      mul_left_comm (w t _) (2 * _), sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← sum_mul, hp, hmu, one_mul]
    unfold W
    ring
  refine (tree_telescope hw N r Ψ (fun t _ ↦ hstep t)).trans ((sub_le_self _ h₀).trans ?_)
  refine (level_mono hw N [] (g := fun t ↦ 2 * log (4/c) * u t + c * v t + c * z t)
    (fun t _ ↦ wide_upper hc (run_lo u c t) (run_hi u hu hc1 t) (hu₀ t)
      (ha t) (hb t) (hv t) (hz t))).trans_eq ?_
  rw [level_add, level_add, level_mul, level_mul, level_mul, he u hmu, he v hmv, he z hmz]

end Entangled
