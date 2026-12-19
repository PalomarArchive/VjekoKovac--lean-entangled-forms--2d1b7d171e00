module

public import Entangled.MoveCone
public import Entangled.ShiftScalar

/-!
# Cone data on the scale and centre space

The normalizer and the endpoint arrays form one map on the positive
half-space. Set the weight equal to the normalizer on inactive vertices.
Then the density at every vertex is the same quotient of coordinates.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion
open scoped Topology NNReal

abbrev WeightData (V D : Type) := ℝ × (V → D → ℝ)

variable {V : Type} {m : ℕ}

def WeightData.reference (W : WeightData V (Fin (m+2))) (n : ℕ) (α : V → ℝ)
    (hα : ∀ i, 0 < α i) :=
  Reference.grid n m (fun i a => W.2 i a / W.1) α hα

variable [DecidableEq V]

def coneData (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (a b : V) (x : ℝ × (V → ℝ)) : WeightData V (Fin (m+2)) :=
  let M := normal n τ U x.1 (x.2 a) (x.2 b)
  (M, fun i l => if i = a then endpoint n τ U l x.1 (x.2 b)
    else if i = b then endpoint n τ (Function.swap U) l x.1 (x.2 a) else M)

variable (n : ℕ) {τ t c : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ} {a b : V} {p : V → ℝ}

/-- The line in joint parameter space gives the identical weight
curve to the one used for the pointwise variation bounds. -/
theorem coneData_line (hab : a ≠ b) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (h : Regular n τ U t (p a) (p b)) (v : Velocity t)
    (w : V → ℝ) (ha : w a = v.x) (hb : w b = v.y) (s : ℝ) :
    let W := coneCurve n hab p ht hτ hU h v
    coneData n τ U a b (t + s * v.d, p + s • w) = (W.M s, W.w s) := by
  have he : ![p a, p b] + s • ![v.x, v.y] =
      ![p a + s * v.x, p b + s * v.y] := by
    funext j
    fin_cases j <;> rfl
  simp only [coneData, coneCurve, normal, endpoint, weightAlong, Velocity.both,
    Velocity.left, Velocity.right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb, he]
  rfl

theorem coneData_reference (hab : a ≠ b) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (h : Regular n τ U t (p a) (p b)) (v : Velocity t)
    (w : V → ℝ) (ha : w a = v.x) (hb : w b = v.y) (s : ℝ)
    (α : V → ℝ) (hα : ∀ i, 0 < α i) :
    (coneData n τ U a b (t + s * v.d, p + s • w)).reference n α hα =
    Reference.grid n m ((coneCurve n hab p ht hτ hU h v).γ s) α hα := by
  rw [coneData_line n hab ht hτ hU h v w ha hb s]
  rfl

variable [Fintype V]

omit [DecidableEq V] in
private theorem extract_dist {ι : Type} [Fintype ι] (k : ι → V) (x y : ℝ × (V → ℝ)) :
    dist (x.1, fun i => x.2 (k i)) (y.1, fun i => y.2 (k i)) ≤ dist x y := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max le_rfl ((dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist x.2 y.2 (k i)))

/-- Uniform joint Lipschitz bound on every positive half-space. -/
theorem coneData_lipschitz (a b : V) (hτ : τ ∈ Icc (0:ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) (hc : 0 < c) :
    LipschitzOnWith (4 / c).toNNReal (coneData n τ U a b) {x | c ≤ x.1} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have he : ∀ p : V → ℝ, (fun i => p (![a, b] i)) = ![p a, p b] := by
    intro p
    funext i
    fin_cases i <;> rfl
  have hn : dist (normal n τ U x.1 (x.2 a) (x.2 b)) (normal n τ U y.1 (y.2 a) (y.2 b)) ≤
      ((4 / c).toNNReal : ℝ) * dist x y := by
    have H := ((normal_control n hτ hU).lipschitz hc).dist_le_mul _
      (show (x.1, fun i => x.2 (![a, b] i)) ∈ {z | c ≤ z.1} from hx) _
      (show (y.1, fun i => y.2 (![a, b] i)) ∈ {z | c ≤ z.1} from hy)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (extract_dist ![a,b] x y) (by positivity))
    simpa [he, normal, show (2:ℝ)*2 = 4 by norm_num] using H
  have hw (T : Fin (m+2) → Fin (m+2) → ℝ) (hu : ∀ i j, T i j ∈ Icc (0:ℝ) 1)
      (d : V) (l : Fin (m+2)) :
      dist (endpoint n τ T l x.1 (x.2 d)) (endpoint n τ T l y.1 (y.2 d)) ≤
        ((4 / c).toNNReal : ℝ) * dist x y := by
    have H := ((endpoint_control n hτ hu l).lipschitz hc).dist_le_mul _
      (show (x.1, fun _ : Fin 1 => x.2 d) ∈ {z | c ≤ z.1} from hx) _
      (show (y.1, fun _ : Fin 1 => y.2 d) ∈ {z | c ≤ z.1} from hy)
    refine H.trans (mul_le_mul ?_ (extract_dist (fun _ : Fin 1 => d) x y)
      dist_nonneg (by positivity))
    exact NNReal.coe_le_coe.mpr (Real.toNNReal_mono
      (div_le_div_of_nonneg_right (by norm_num) hc.le))
  rw [Prod.dist_eq]
  refine max_le hn ((dist_pi_le_iff (by positivity)).mpr fun i =>
    (dist_pi_le_iff (by positivity)).mpr fun l => ?_)
  simp only [coneData]
  split
  · exact hw _ hU _ _
  split
  · exact hw _ (fun i j => hU j i) _ _
  exact hn

theorem coneData_diff (h : Regular n τ U t (p a) (p b)) :
    DifferentiableAt ℝ (coneData n τ U a b) (t,p) := by
  have hn : DifferentiableAt ℝ (fun x : ℝ × (V → ℝ) =>
      normal n τ U x.1 (x.2 a) (x.2 b)) (t,p) := by
    exact h.center.comp (t,p) (f := fun x => (x.1, ![x.2 a, x.2 b]))
      (differentiableAt_fst.prodMk (differentiableAt_pi.mpr fun i => by
        fin_cases i
        · change DifferentiableAt ℝ (fun x : ℝ × (V → ℝ) => x.2 a) (t,p)
          fun_prop
        · change DifferentiableAt ℝ (fun x : ℝ × (V → ℝ) => x.2 b) (t,p)
          fun_prop))
  refine hn.prodMk (differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun l => ?_)
  by_cases ha : i = a
  · simp only [ite_eq_left ha, endpoint]
    exact (h.left l).comp (t,p) (f := fun x => (x.1, fun _ => x.2 b)) (by fun_prop)
  by_cases hb : i = b
  · simp only [ite_eq_right ha, ite_eq_left hb, endpoint]
    exact (h.right l).comp (t,p) (f := fun x => (x.1, fun _ => x.2 a)) (by fun_prop)
  simpa only [coneData, ite_eq_right ha, ite_eq_right hb] using hn

end Entangled.ContinuousGrid
