module

public import Entangled.GreenOps

@[expose] public section

/-!
# An exact two-coordinate identity for a general Schwartz kernel

Subtract a constant in each selected coordinate, using cancellation before
any differentiation. Use the Green identity once per leaf. The mixed
derivative lands on the original kernel and each of the four resulting
terms contains one odd wavelet or smoothed difference on each edge.
-/

noncomputable section
namespace Entangled.Green
open MeasureTheory Set SchwartzMap Exponential
open scoped ENNReal LineDeriv

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Input V} {i j : V}

omit [Fintype V] in
private theorem wave_deriv (ha : Good A) (hc : Continuous A) (i : V) (v : V → ℝ) :
    HasLineDerivAt ℝ (op W i A) (op P i A v - A v) v (dir i) := by
  obtain ⟨_, M, h⟩ := ha
  have hd := odd_deriv (a := fun s : ℝ => A (v + s • dir i))
    (hc.comp (by fun_prop : Continuous (fun s : ℝ => v + s • dir i)))
    (M := M) (fun s => h _) 0
  unfold HasLineDerivAt op
  unfold odd at hd
  simpa only [smooth, add_smul, add_assoc, zero_smul, add_zero, zero_add] using hd

omit [Fintype V] in
theorem diff_eq (ha : Good A) (hc : Continuous A) (i : V) (v : V → ℝ) :
    diff i A v =
    v i • ∫ r in Ioc (0 : ℝ) 1, op W i A (Function.update v i (v i * r)) := by
  obtain ⟨_, M, h⟩ := ha
  let a (s : ℝ) := A (Function.update v i s)
  have hc' : Continuous a := hc.comp (by simp_rw [show Function.update v i = fun s => v + (s - v i) • dir i from funext (replace i v)]; fun_prop : Continuous (Function.update v i))
  have he (K : ℝ → ℝ) (s : ℝ) : op K i A (Function.update v i s) =
      ∫ t : ℝ, a (s + t) * (K t : ℂ) := by
    have hu (t : ℝ) : Function.update v i s + t • dir i = Function.update v i (s+t) := by
      rw [replace, replace, add_assoc, ← add_smul, sub_add_eq_add_sub]
    simp only [op, hu, a]
  have hv : op P i A v = smooth a (v i) := by simpa [smooth] using he P (v i)
  unfold diff baseValue
  rw [hv, he P 0]
  simp_rw [he W]
  exact smooth_difference hc' (M := M) (fun t => h _) _

omit [DecidableEq V] in
def J (A B : Input V) (k : 𝓢(V → ℝ, ℂ)) := ∫ v, A v * B v * k v

omit [DecidableEq V] in
private theorem swap (A B : Input V) (k : 𝓢(V → ℝ, ℂ)) : J A B k = J B A k := by
  unfold J
  simp_rw [mul_comm (A _) (B _)]

omit [DecidableEq V] in
private theorem sub (ha : Good A) {C : Input V} (hc : Good C) (hb : Good B)
    (k : 𝓢(V → ℝ, ℂ)) :
    J (fun v => A v - C v) B k = J A B k - J C B k := by
  simp only [J, sub_mul, integral_sub ((ha.mul hb).integrable k) ((hc.mul hb).integrable k)]

private theorem ibp (ha : Good A) (hc : Continuous A) (hb : Good B) (hf : Free i B)
    (k : 𝓢(V → ℝ, ℂ)) :
    J (fun v => A v - baseValue i A v) B k =
    J (diff i A) B k + J (op W i A) B (∂_{dir i} k) := by
  have hd (v : V → ℝ) : HasLineDerivAt ℝ (fun x => op W i A x * B x)
      ((op P i A v - A v) * B v) v (dir i) := by
    simp only [HasLineDerivAt, hf v]
    exact (wave_deriv ha hc i v).mul_const (B v)
  have hk (v : V → ℝ) : HasLineDerivAt ℝ k ((∂_{dir i} k) v) v (dir i) := by
    rw [lineDerivOp_apply_eq_fderiv]
    exact (k.hasFDerivAt v).hasLineDerivAt _
  have hx : J (op W i A) B (∂_{dir i} k) = -J (fun v => op P i A v - A v) B k :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (v := dir i)
      (f := fun x => op W i A x * B x) (g := k)
      (f' := fun x => (op P i A x - A x) * B x) (g' := ⇑(∂_{dir i} k : 𝓢(V → ℝ, ℂ)))
      ((((ha.smooth i).sub ha).mul hb).integrable k)
      (((ha.wave i).mul hb).integrable (∂_{dir i} k)) (((ha.wave i).mul hb).integrable k)
      (fun x _ => hd x) (fun x _ => hk x)
  rw [hx, sub ha (ha.base i) hb, sub (ha.smooth i) ha hb]
  unfold diff
  rw [sub (ha.smooth i) (ha.base i) hb]
  abel

theorem expand (ha : Good A) (hc : Continuous A) (hb : Good B) (hd : Continuous B)
    (hij : i ≠ j) (hf : Free i B) (hg : Free j A) (k : 𝓢(V → ℝ, ℂ))
    (hi : ∀ v, (∫ t : ℝ, k (Function.update v i t)) = 0)
    (hj : ∀ v, (∫ t : ℝ, k (Function.update v j t)) = 0) :
    J A B k = J (diff i A) (diff j B) k +
      J (op W i A) (diff j B) (∂_{dir i} k) +
      J (diff i A) (op W j B) (∂_{dir j} k) +
      J (op W i A) (op W j B) (∂_{dir j} (∂_{dir i} k)) := by
  let U : Input V := fun v => A v - baseValue i A v
  let D : Input V := fun v => B v - baseValue j B v
  have hD : Good D := hb.sub (hb.base j)
  have hfD : Free i D := hf.sub (hf.base hij.symm)
  have h1 : J A B k = J U D k := by
    have h2 : J (baseValue i A) D k = 0 :=
      cancel ((ha.base i).mul hD) ((free_base i A).mul hfD) k hi
    have h3 : J (baseValue j B) A k = 0 :=
      cancel ((hb.base j).mul ha) ((free_base j B).mul hg) k hj
    unfold U
    rw [sub ha (ha.base i) hD, h2, sub_zero, swap A D]
    unfold D
    rw [sub hb (hb.base j) ha, h3, sub_zero, swap]
  rw [h1]
  unfold U
  rw [ibp ha hc hD hfD, swap (diff i A) D, swap (op W i A) D]
  unfold D
  rw [ibp hb hd (ha.diff i) (hg.diff hij), ibp hb hd (ha.wave i) (hg.op W i),
    swap (diff j B) (diff i A), swap (diff j B) (op W i A), swap (op W j B) (diff i A),
    swap (op W j B) (op W i A)]
  abel

end Entangled.Green
