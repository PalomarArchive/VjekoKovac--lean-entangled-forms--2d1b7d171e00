module

public import Entangled.MoveWeights
public import Entangled.ShiftBudget

/-!
# Curves of the actual nontangential weights

Use the total differential of each envelope where it exists. The
direction may involve time and either centre, with components of
absolute value at most t. Only weights vary along these curves.
The reference masses for §4.3 stay fixed at the initial parameters.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Set Finset ContinuousGrid Cone
open scoped ENNReal

section Curve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev At (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) : Prop :=
  DifferentiableAt ℝ (fun z : ℝ × (ι → ℝ) => Cone.envelope f z.1 z.2) (t,p)

def weightAlong (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (v : ℝ × (ι → ℝ)) (s : ℝ) :=
  Cone.envelope f (t + s * v.1) (p + s • v.2)

def weightSlope (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (v : ℝ × (ι → ℝ)) :=
  fderiv ℝ (fun z : ℝ × (ι → ℝ) => Cone.envelope f z.1 z.2) (t,p) v

omit [DecidableEq ι] in
theorem along_deriv {f : ℝ × (ι → ℝ) → ℝ} {t : ℝ} {p : ι → ℝ}
    (h : At f t p) (v : ℝ × (ι → ℝ)) :
    HasDerivAt (weightAlong f t p v) (weightSlope f t p v) 0 := by
  have hd : HasDerivAt (fun s : ℝ => (t,p) + s • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (t,p))
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

theorem slope_bound (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ)
    (v : ℝ × (ι → ℝ)) (hv : |v.1| ≤ t) (hp : ∀ i, |v.2 i| ≤ t) :
    |weightSlope f t p v| ≤ t * gradientSize f t p := by
  let A := fderiv ℝ (fun z : ℝ × (ι → ℝ) => Cone.envelope f z.1 z.2) (t,p)
  have he : v = v.1 • ((1,0) : ℝ × (ι → ℝ)) +
      ∑ i, v.2 i • ((0, Pi.single i 1) : ℝ × (ι → ℝ)) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
  change |A v| ≤ t * (|A (1,0)| + ∑ i, |A (0, Pi.single i 1)|)
  conv_lhs => rw [he, map_add, map_smul, map_sum]
  rw [mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · rw [smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  · refine sum_le_sum fun i _ => ?_
    rw [map_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)

theorem slope_relative {f : ℝ × (ι → ℝ) → ℝ} {d : ℕ} {a b t : ℝ}
    (h : Control f d a b) (ht : 0 < t) (p : ι → ℝ)
    (v : ℝ × (ι → ℝ)) (hv : |v.1| ≤ t) (hp : ∀ i, |v.2 i| ≤ t) :
    |weightSlope f t p v| ≤ 2 * d * Cone.envelope f t p := by
  refine (slope_bound f t p v hv hp).trans
    ((mul_le_mul_of_nonneg_left (h.gradientSize_bound ht p).2 ht.le).trans_eq ?_)
  field_simp

end Curve

variable {V : Type} [DecidableEq V] {n m : ℕ} {a b : V} {t τ : ℝ} {p : V → ℝ}
    {U : Fin (m+2) → Fin (m+2) → ℝ}

/-- The exact differentiability required at the three base points. -/
structure Regular (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ) (t x y : ℝ) : Prop where
  center : At (normalData n τ U) t ![x,y]
  left : ∀ i, At (endpointData n τ U i) t (fun _ => y)
  right : ∀ i, At (endpointData n τ (Function.swap U) i) t (fun _ => x)

/-- A scaled time and two centre components. -/
structure Velocity (t : ℝ) where
  d : ℝ
  x : ℝ
  y : ℝ
  hd : |d| ≤ t
  hx : |x| ≤ t
  hy : |y| ≤ t

namespace Velocity
variable (v : Velocity t)
def both := (v.d, ![v.x,v.y])
def left := (v.d, fun _ : Fin 1 => v.y)
def right := (v.d, fun _ : Fin 1 => v.x)
theorem bound (i : Fin 2) : |v.both.2 i| ≤ t := by
  fin_cases i
  · exact v.hx
  · exact v.hy
end Velocity

/-- The mass inequalities on the enlarged reference cells hold with
constant one. The two endpoint weights and the normalizer here are the
cone suprema, including their lower cutoffs. -/
def coneCurve (n : ℕ) {a b : V} (hab : a ≠ b) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (h : Regular n τ U t (p a) (p b)) (v : Velocity t) :
    Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) τ :=
  let c := normalData n τ U
  let x := ![p a, p b]
  let M := weightAlong c t x v.both
  let dm := weightSlope c t x v.both
  let F := endpointData n τ U
  let G := endpointData n τ (Function.swap U)
  have hτ' := Ioc_subset_Icc_self hτ
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  have h0 : M 0 = normal n τ U t (p a) (p b) := by
    simp [M, weightAlong, normal, c, x]
  have hpos := (normal_bounds n hτ' hU ht (p a) (p b)).1
  { a := a
    b := b
    distinct := hab
    M := M
    dM := dm
    w s i l := if i = a then weightAlong (F l) t (fun _ => p b) v.left s
      else if i = b then weightAlong (G l) t (fun _ => p a) v.right s else M s
    dw i l := if i = a then weightSlope (F l) t (fun _ => p b) v.left
      else if i = b then weightSlope (G l) t (fun _ => p a) v.right else dm
    diffM := along_deriv h.center _
    diffw i l := by
      by_cases ha : i = a
      · simp only [ite_eq_left ha]; exact along_deriv (h.left l) _
      by_cases hb : i = b
      · simp only [ite_eq_right ha, ite_eq_left hb]; exact along_deriv (h.right l) _
      simp only [ite_eq_right ha, ite_eq_right hb]
      exact along_deriv h.center _
    other i ha hb s l := by simp only [ite_eq_right ha, ite_eq_right hb]
    cutoff := hτ.1
    low := h0.symm ▸ hpos
    high := h0.symm ▸ (normal_bounds n hτ' hU ht (p a) (p b)).2
    floor i l := by
      by_cases ha : i = a
      · simpa only [ite_eq_left ha, endpoint, F, weightAlong, zero_mul, add_zero, zero_smul] using
          (endpoint_bounds n hτ' hU l ht (p b)).1
      by_cases hb : i = b
      · simpa only [ite_eq_right ha, ite_eq_left hb, endpoint, G, weightAlong, zero_mul, add_zero, zero_smul]
          using (endpoint_bounds n hτ' hU' l ht (p a)).1
      simp only [ite_eq_right ha, ite_eq_right hb, h0]
      exact (half_le_self hτ'.1).trans hpos
    ref i := enlargedMass_nonneg n m ht (p i)
    avg i := by
      conv_rhs => rw [h0]
      by_cases ha : i = a
      · subst i
        simp only [ite_true, F, weightAlong, zero_mul, add_zero, zero_smul]
        exact (endpointMean_le_normal n hτ' hU ht (p a) (p b)).1
      by_cases hb : i = b
      · subst i
        simp only [ite_eq_right ha, ite_true, G, weightAlong, zero_mul, add_zero, zero_smul]
        exact (endpointMean_le_normal n hτ' hU ht (p a) (p b)).2
      simp only [ite_eq_right ha, ite_eq_right hb, ← sum_mul, enlargedMass_sum n m ht, one_mul, h0, le_refl]
  }


private theorem endpoint_spend (n : ℕ) (ht : 0 < t) (τ : ℝ)
    (U : Fin (m+2) → Fin (m+2) → ℝ) (x y : ℝ) (v : ℝ × (Fin 1 → ℝ))
    (hd : |v.1| ≤ t) (hv : ∀ i, |v.2 i| ≤ t) :
    ENNReal.ofReal (∑ i, enlargedMass n m t x i *
      |weightSlope (endpointData n τ U i) t (fun _ => y) v|) ≤
      ENNReal.ofReal t * ∑ i, endpointMotion n τ U i t (x,y) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (enlargedMass_nonneg n m ht x i) (abs_nonneg _)), Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (enlargedMass_nonneg n m ht x i), endpointMotion, mul_left_comm]
  exact mul_le_mul_right (by
    rw [← ENNReal.ofReal_mul ht.le]
    exact ENNReal.ofReal_le_ofReal (slope_bound _ _ _ _ hd hv)) _

theorem cone_motion (n : ℕ) {a b : V} (hab : a ≠ b) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (h : Regular n τ U t (p a) (p b)) (v : Velocity t) :
    let W := coneCurve n hab p ht hτ hU h v
    ENNReal.ofReal (W.M 0 * W.e) ≤ ENNReal.ofReal t * coneMotion n τ U t (p a,p b) := by
  dsimp only
  rw [Weights.me, add_assoc, coneMotion, mul_add, mul_add]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_add_le.trans
    (add_le_add ?_ ?_)))
  · rw [normalMotion, ← ENNReal.ofReal_mul ht.le]
    exact ENNReal.ofReal_le_ofReal (slope_bound _ _ _ v.both v.hd v.bound)
  · simp only [Weights.spend, coneCurve, ite_true]
    exact endpoint_spend n ht τ U _ _ v.left v.hd (fun _ => v.hy)
  · simp only [Weights.spend, coneCurve, ite_true, ite_eq_right (Ne.symm hab)]
    exact endpoint_spend n ht τ (Function.swap U) _ _ v.right v.hd (fun _ => v.hx)

theorem cone_speed (n : ℕ) {a b : V} (hab : a ≠ b) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (h : Regular n τ U t (p a) (p b)) (v : Velocity t) (i : V) (x : Fin (m+2)) :
    (coneCurve n hab p ht hτ hU h v).speed i x ≤ 8 := by
  let W := coneCurve n hab p ht hτ hU h v
  have hτ' := Ioc_subset_Icc_self hτ
  have hn : |W.dM| ≤ 4 * W.M 0 := by
    have H := slope_relative (normal_control n hτ' hU) ht ![p a,p b] v.both v.hd v.bound
    norm_num at H
    simpa only [W, coneCurve, weightAlong, zero_mul, add_zero, zero_smul] using H
  have hw : |W.dw i x| ≤ 4 * W.w 0 i x := by
    by_cases ha : i = a
    · have H := slope_relative (endpoint_control n hτ' hU x) ht
        (fun _ => p b) v.left v.hd (fun _ => v.hy)
      norm_num at H
      refine le_trans (b := 2 * W.w 0 i x) ?_ (mul_le_mul_of_nonneg_right
        (by norm_num) (W.wpos i x).le)
      simpa only [W, coneCurve, ite_eq_left ha, weightAlong, zero_mul, add_zero, zero_smul] using H
    by_cases hb : i = b
    · have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
      have H := slope_relative (endpoint_control n hτ' hU' x) ht
        (fun _ => p a) v.right v.hd (fun _ => v.hx)
      norm_num at H
      refine le_trans (b := 2 * W.w 0 i x) ?_ (mul_le_mul_of_nonneg_right
        (by norm_num) (W.wpos i x).le)
      simpa only [W, coneCurve, ite_eq_right ha, ite_eq_left hb, weightAlong,
        zero_mul, add_zero, zero_smul] using H
    simp only [W, coneCurve, ite_eq_right ha, ite_eq_right hb]
    exact hn
  exact (add_le_add ((div_le_iff₀ W.pos).mpr hn) ((div_le_iff₀ (W.wpos i x)).mpr hw)).trans
    (by norm_num)

end Entangled.Motion
