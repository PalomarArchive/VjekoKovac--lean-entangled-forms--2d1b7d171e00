module

public import Entangled.ShiftChain

/-!
# Simultaneous variations in the centre plane

The first argument of each function selects the weights. The second
selects the scale and centres of the Gaussian reference measures.
On the diagonal these are the parameters of the same integral.
Rescale the shift by y = t • u before taking a time derivative, so the
Gaussian density in u stays fixed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport
open MeasureTheory Set Finset Filter
open scoped Topology

abbrev Space (V : Type) := Plane × (V → ℝ)
abbrev State (V : Type) := ℝ × (V → ℝ)
abbrev Observable (V : Type) := State V × State V → ℝ

variable {V D : Type} [Fintype V] [DecidableEq V]

def point (L : Forms V) (t : ℝ) (x : Space V) : State V :=
  (t, center L x.1 + t • x.2)

def value (L : Forms V) (F : Observable V) (t : ℝ) (x : Space V) :=
  F (point L t x, point L t x)

def alongWeight (F : Observable V) (a v : State V) :=
  fderiv ℝ F (a,a) (v,0)

def alongMass (F : Observable V) (a v : State V) :=
  fderiv ℝ F (a,a) (0,v)

variable {L : Forms V} {F : Observable V} {a v : State V} {t : ℝ} {x : Space V}

omit [DecidableEq V] in
theorem weight_line (hf : DifferentiableAt ℝ F (a,a)) (v : State V) :
    HasDerivAt (fun s : ℝ => F (a + s • v,a)) (alongWeight F a v) 0 := by
  have hc : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hc.prodMk (hasDerivAt_const _ a)) (by simp)

omit [DecidableEq V] in
theorem mass_line (hf : DifferentiableAt ℝ F (a,a)) (v : State V) :
    HasDerivAt (fun s : ℝ => F (a,a + s • v)) (alongMass F a v) 0 := by
  have hc : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ a).prodMk hc) (by simp)

omit [DecidableEq V] in
theorem weight_scaled (hf : DifferentiableAt ℝ F (a,a)) (v : State V) (k : ℝ) :
    alongWeight F a (k • v) = k * deriv (fun s : ℝ => F (a + s • v,a)) 0 := by
  rw [(weight_line hf v).deriv, alongWeight, alongWeight,
    show (k • v,(0 : State V)) = k • (v, (0 : State V)) by simp [Prod.smul_mk],
    map_smul, smul_eq_mul]

omit [DecidableEq V] in
theorem time_deriv (hf : DifferentiableAt ℝ F (point L t x, point L t x)) :
    HasDerivAt (fun s => value L F s x)
      (alongWeight F (point L t x) (1,x.2) + alongMass F (point L t x) (1,x.2)) t := by
  have hp : HasDerivAt (fun s => point L s x) (1,x.2) t := by
    exact (hasDerivAt_id' t).prodMk (by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const x.2).const_add (center L x.1))
  unfold alongWeight alongMass
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact hf.hasFDerivAt.comp_hasDerivAt t (hp.prodMk hp)

omit [DecidableEq V] in
theorem time_scaled (hf : DifferentiableAt ℝ F (point L t x, point L t x)) :
    t * deriv (fun s => value L F s x) t =
      alongWeight F (point L t x) (t,t • x.2) + alongMass F (point L t x) (t,t • x.2) := by
  rw [(time_deriv hf).deriv, mul_add]
  unfold alongWeight alongMass
  rw [show ((t,t • x.2) : State V) = t • ((1,x.2) : State V) by simp [Prod.smul_mk],
    show (t • ((1,x.2) : State V),(0 : State V)) = t • (((1,x.2) : State V), (0 : State V)) by
      simp [Prod.smul_mk],
    show ((0 : State V), t • ((1,x.2) : State V)) = t • ((0 : State V), ((1,x.2) : State V)) by
      simp [Prod.smul_mk], map_smul, map_smul, smul_eq_mul, smul_eq_mul]

omit [Fintype V] in
/-- At fixed scale the simultaneous plane and shift velocity induces
a centre velocity multiplied by t. -/
theorem point_direction (L : Forms V) (t : ℝ) (x : Space V) (w : Plane) (β : ℝ)
    (i : V) (s : ℝ) :
    point L t (x + s • (t • w, -β • Pi.single i 1)) =
      point L t x + s • ((0 : ℝ),t • (fun j => L j w - if i = j then β else 0)) := by
  ext j
  · simp [point]
  · by_cases hi : j = i
    · subst j
      simp [point, center]
      ring
    simp [point, center, hi, Ne.symm hi]
    ring

theorem space_deriv (hf : DifferentiableAt ℝ F (point L t x, point L t x))
    (w : Plane) (β : ℝ) (i : V) :
    let b : State V := (0,t • (fun j => L j w - if i = j then β else 0))
    HasDerivAt (fun s : ℝ => value L F t (x + s • (t • w, -β • Pi.single i 1)))
      (alongWeight F (point L t x) b + alongMass F (point L t x) b) 0 := by
  intro b
  simp only [value, point_direction]
  have hp : HasDerivAt (fun s : ℝ => point L t x + s • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add (point L t x)
  unfold alongWeight alongMass
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp.prodMk hp) (by simp)

section Frozen
variable [Fintype D] (R : Reference V D) (E : (V → D → ℝ) → ℝ) (M : ℝ) (p u : V → ℝ)

/-- The time derivative of the frozen part already contains the
transport term ∑ uᵢ Aᵢ from the change of shift coordinates. -/
theorem frozen_time (ht : 0 < t)
    (hF : DifferentiableAt ℝ F ((t,p),(t,p)))
    (hf : ∀ q : State V, F ((t,p),q) = M * E (R.mass q.1 q.2))
    (hE : DifferentiableAt ℝ E (R.mass t p)) :
    alongMass F (t,p) (t,t • u) =
      (∑ i, R.α i * (M * R.P E t p i)) + ∑ i, u i * (M * R.A E t p i) := by
  have h₁ := hF.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t ((t,p) : State V)).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))) (by rfl)
  have he : alongMass F (t,p) (1,0) =
      M * deriv (fun s => E (R.mass s p)) t := by
    change HasDerivAt (fun s => F ((t,p), (s,p))) _ _ at h₁
    simp_rw [hf] at h₁
    rw [alongMass, ← h₁.deriv]
    exact deriv_const_mul _ (hE.hasFDerivAt.comp_hasDerivAt t (R.mass_time ht p)).differentiableAt
  have hc : alongMass F (t,p) (0,u) =
      M * deriv (fun s : ℝ => E (R.mass t (p + s • u))) 0 := by
    have H := mass_line hF (0,u)
    simp only [hf, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] at H
    rw [← H.deriv]
    exact deriv_const_mul _ (hE.hasFDerivAt.comp_hasDerivAt_of_eq 0 (R.mass_center ht p u) (by simp)).differentiableAt
  have hs : ((t,t • u) : State V) = t • ((1,0) + ((0,u) : State V)) := by
    simp [Prod.mk_add_mk, Prod.smul_mk]
  rw [hs, alongMass, show ((0 : State V), t • ((1,0) + ((0,u) : State V))) =
      t • (((0 : State V), ((1,0) : State V)) + (0, (0,u))) by
        simp [Prod.smul_mk, Prod.mk_add_mk], map_smul, map_add, smul_eq_mul]
  change t * (alongMass F (t,p) (1,0) + alongMass F (t,p) (0,u)) = _
  rw [he, hc, mul_add, mul_left_comm t M, mul_left_comm t M,
    R.time_E E ht p hE, R.center_direction E ht p u hE, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem frozen_space (ht : 0 < t) (i : V)
    (hF : DifferentiableAt ℝ F ((t,p),(t,p)))
    (hf : ∀ q : State V, F ((t,p),q) = M * R.A E q.1 q.2 i)
    (hD : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t p)) :
    alongMass F (t,p) (0,t • u) =
      (∑ j, u j * (M * R.Q E t p i j)) + u i * (M * R.P E t p i) := by
  have H := mass_line hF (0,u)
  simp only [hf, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] at H
  have he : DifferentiableAt ℝ (fun s : ℝ => R.A E t (p + s • u) i) 0 := by
    have hd := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (R.mass_center ht p u) (by simp)
    exact ((hd.clm_apply (R.first_center ht p u i)).const_mul t).differentiableAt
  have heq : alongMass F (t,p) (0,u) =
      M * deriv (fun s : ℝ => R.A E t (p + s • u) i) 0 := by
    rw [← H.deriv]
    exact deriv_const_mul _ he
  rw [alongMass, show ((0 : State V), ((0,t • u) : State V)) =
      t • ((0 : State V), ((0,u) : State V)) by simp [Prod.smul_mk], map_smul, smul_eq_mul]
  change t * alongMass F (t,p) (0,u) = _
  rw [heq, mul_left_comm t M, R.center_A_direction E ht p u i hD, mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (by ring)
end Frozen

end Entangled.ContinuousGrid.Transport
