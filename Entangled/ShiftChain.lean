module

public import Entangled.ShiftHeat
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Centre and scale differentiation with weights fixed

The array consists of actual cell integrals against Gaussian measures of
variance αᵢt², multiplied by weights constant on each cell. The formulas of
§6.2 hold for every differentiable functional on this array with the stated
pointwise differentiability of its differential. Changes of the weights
themselves are a separate part of the argument.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory

/-- Fixed data at a point of the heat calculation. At grid size m the
cell measures are `cellMeasure n m a`, also for the outside label a = 0. -/
structure Reference (V D : Type) where
  μ : V → D → Measure ℝ
  le : ∀ i a, μ i a ≤ volume
  γ : V → D → ℝ
  α : V → ℝ
  pos : ∀ i, 0 < α i

namespace Reference

variable {V D : Type} (R : Reference V D)

/-- The reweighted Gaussian masses. -/
def mass (t : ℝ) (p : V → ℝ) (i : V) (a : D) : ℝ :=
  R.γ i a * gaussianCell (R.μ i a) (R.α i * t^2) (p i)

variable [DecidableEq V]

/-- First centre derivative, supported just on one vertex. -/
def first (t : ℝ) (p : V → ℝ) (i j : V) (a : D) : ℝ :=
  if j = i then R.γ j a * gaussianCellFirst (R.μ j a) (R.α j * t^2) (p j) else 0

/-- The derivative of the direction itself on that vertex. -/
def second (t : ℝ) (p : V → ℝ) (i j : V) (a : D) : ℝ :=
  if j = i then R.γ j a * gaussianCellSecond (R.μ j a) (R.α j * t^2) (p j) else 0

variable [Fintype V] [Fintype D]

theorem mass_center {t : ℝ} (ht : 0 < t) (p v : V → ℝ) :
    HasDerivAt (fun u : ℝ => R.mass t (p + u • v)) (∑ i, v i • R.first t p i) 0 := by
  rw [hasDerivAt_pi]
  intro j
  rw [hasDerivAt_pi]
  intro a
  simp only [Finset.sum_apply, Pi.smul_apply, first, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hs : 0 < R.α j * t^2 := mul_pos (R.pos j) (sq_pos_of_pos ht)
  have he := (gaussianCell_first (R.le j a) hs (p j + 0*v j)).2.comp 0
    (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (p j))
  refine (he.const_mul (R.γ j a)).congr_deriv ?_
  simp only [zero_mul, add_zero, one_mul]
  ring

omit [Fintype V] in
theorem first_center {t : ℝ} (ht : 0 < t) (p v : V → ℝ) (i : V) :
    HasDerivAt (fun u : ℝ => R.first t (p + u • v) i) (v i • R.second t p i) 0 := by
  rw [hasDerivAt_pi]
  intro j
  rw [hasDerivAt_pi]
  intro a
  by_cases h : j = i
  · subst j
    simp only [first, second, ite_true, Pi.smul_apply, smul_eq_mul]
    have hs : 0 < R.α i * t^2 := mul_pos (R.pos i) (sq_pos_of_pos ht)
    have he := (gaussianCell_second (R.le i a) hs (p i + 0*v i)).2.comp 0
      (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (p i))
    refine (he.const_mul (R.γ i a)).congr_deriv ?_
    simp only [zero_mul, add_zero, one_mul]
    ring
  · simp only [first, second, ite_eq_right h, Pi.smul_apply, smul_zero]
    exact hasDerivAt_const _ _

theorem mass_time {t : ℝ} (ht : 0 < t) (p : V → ℝ) :
    HasDerivAt (fun u : ℝ => R.mass u p) (∑ i, (R.α i*t) • R.second t p i) t := by
  rw [hasDerivAt_pi]
  intro j
  rw [hasDerivAt_pi]
  intro a
  simp only [Finset.sum_apply, Pi.smul_apply, second, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ((gaussianCell_scale (R.le j a) (R.pos j) ht (p j)).const_mul (R.γ j a)).congr_deriv ?_
  ring


variable (E : (V → D → ℝ) → ℝ)

/-- First variation in the direction t times the centre derivative. -/
def A (t : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  t * fderiv ℝ E (R.mass t p) (R.first t p i)

/-- First variation in the direction t² times the second centre derivative. -/
def P (t : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  t^2 * fderiv ℝ E (R.mass t p) (R.second t p i)

/-- Second variation in the two first-derivative directions. The outer
derivative is taken in direction j. No symmetry is needed for this identity. -/
def Q (t : ℝ) (p : V → ℝ) (i j : V) : ℝ :=
  t^2 * fderiv ℝ (fderiv ℝ E) (R.mass t p) (R.first t p j) (R.first t p i)

theorem center_direction {t : ℝ} (ht : 0 < t) (p v : V → ℝ)
    (hE : DifferentiableAt ℝ E (R.mass t p)) :
    t * deriv (fun u : ℝ => E (R.mass t (p + u • v))) 0 = ∑ i, v i * R.A E t p i := by
  have he := hE.hasFDerivAt.comp_hasDerivAt_of_eq 0 (R.mass_center ht p v) (by simp)
  change t * deriv (E ∘ fun u : ℝ => R.mass t (p + u • v)) 0 = _
  rw [he.deriv, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, A, mul_left_comm]

theorem center_A_direction {t : ℝ} (ht : 0 < t) (p v : V → ℝ) (i : V)
    (hE : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t p)) :
    t * deriv (fun u : ℝ => R.A E t (p + u • v) i) 0 =
      (∑ j, v j * R.Q E t p i j) + v i * R.P E t p i := by
  have he := hE.hasFDerivAt.comp_hasDerivAt_of_eq 0 (R.mass_center ht p v) (by simp)
  have hc := (he.clm_apply (R.first_center ht p v i)).const_mul t
  have h : deriv (fun u : ℝ => R.A E t (p + u • v) i) 0 =
      t * (fderiv ℝ (fderiv ℝ E) (R.mass t p) (∑ j, v j • R.first t p j)
        (R.first t p i) + fderiv ℝ E (R.mass t p) (v i • R.second t p i)) := by
    simpa only [A, Function.comp_apply, zero_smul, add_zero] using hc.deriv
  rw [h, ← mul_assoc, ← sq, mul_add, map_sum, sum_apply, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · rw [map_smul, smul_apply, smul_eq_mul, Q, mul_left_comm]
  · rw [map_smul, smul_eq_mul, P, mul_left_comm]

theorem center_E {t : ℝ} (ht : 0 < t) (p : V → ℝ) (j : V)
    (hE : DifferentiableAt ℝ E (R.mass t p)) :
    t * deriv (fun u : ℝ => E (R.mass t (p + u • Pi.single j 1))) 0 = R.A E t p j := by
  rw [R.center_direction E ht _ _ hE]
  simp [Pi.single_apply, ite_mul]

theorem center_A {t : ℝ} (ht : 0 < t) (p : V → ℝ) (i j : V)
    (hE : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t p)) :
    t * deriv (fun u : ℝ => R.A E t (p + u • Pi.single j 1) i) 0 =
      R.Q E t p i j + if i = j then R.P E t p i else 0 := by
  rw [R.center_A_direction E ht _ _ _ hE]
  simp [Pi.single_apply, ite_mul]

/-- At fixed weights the only role of scale variation is through the first
variations in the second-derivative directions. -/
theorem time_E {t : ℝ} (ht : 0 < t) (p : V → ℝ)
    (hE : DifferentiableAt ℝ E (R.mass t p)) :
    t * deriv (fun u : ℝ => E (R.mass u p)) t = ∑ i, R.α i * R.P E t p i := by
  have he := hE.hasFDerivAt.comp_hasDerivAt t (R.mass_time ht p)
  change t * deriv (E ∘ fun u : ℝ => R.mass u p) t = _
  rw [he.deriv, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, P]
  ring


open scoped Topology

theorem Q_symmetric {t : ℝ} (p : V → ℝ)
    (hE : ∀ᶠ u in 𝓝 (R.mass t p), DifferentiableAt ℝ E u)
    (hD : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t p)) (i j : V) :
    R.Q E t p i j = R.Q E t p j i := by
  unfold Q
  rw [second_derivative_symmetric_of_eventually_of_real
    (f := E) (f' := fderiv ℝ E) (hE.mono fun _ h => h.hasFDerivAt)
    hD.hasFDerivAt (R.first t p j) (R.first t p i)]

/-- Cancellation of the first variations in the second-derivative
directions. The identity is pointwise and does not use any spatial
integration by parts. -/
theorem cancel_P {t : ℝ} (ht : 0 < t) (p : V → ℝ) (v : V → V → ℝ)
    (hv : ∀ i, v i i = R.α i) (hE : DifferentiableAt ℝ E (R.mass t p))
    (hD : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t p)) :
    (∑ i, t * deriv (fun u : ℝ => R.A E t (p + u • v i) i) 0) -
      t * deriv (fun u : ℝ => E (R.mass u p)) t =
        ∑ i, ∑ j, v i j * R.Q E t p i j := by
  rw [R.time_E E ht _ hE, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    by rw [R.center_A_direction E ht _ _ _ hD, hv, add_sub_cancel_right]

/-- On a star indexed by V with row r the mixed row-column coefficients
cancel pairwise. The remaining double sum includes the column diagonal. -/
theorem cancel_star {t : ℝ} (ht : 0 < t) (p : V → ℝ) (r : V) (v : V → V → ℝ)
    (hv : ∀ i, v i i = R.α i) (hcross : ∀ i, i ≠ r → v r i + v i r = 0)
    (hE : ∀ᶠ u in 𝓝 (R.mass t p), DifferentiableAt ℝ E u)
    (hD : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t p)) :
    (∑ i, t * deriv (fun u : ℝ => R.A E t (p + u • v i) i) 0) -
      t * deriv (fun u : ℝ => E (R.mass u p)) t =
        R.α r * R.Q E t p r r +
          ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r, v i j * R.Q E t p i j := by
  rw [R.cancel_P E ht p v hv hE.self_of_nhds hD]
  have hs (i : V) : (∑ j, v i j * R.Q E t p i j) =
      v i r * R.Q E t p i r + ∑ j ∈ Finset.univ.erase r, v i j * R.Q E t p i j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp_rw [hs]
  rw [hv, Finset.sum_add_distrib]
  have hz : (∑ j ∈ Finset.univ.erase r, v r j * R.Q E t p r j) +
      (∑ i ∈ Finset.univ.erase r, v i r * R.Q E t p i r) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [R.Q_symmetric E p hE hD i r, ← add_mul, hcross i (Finset.mem_erase.mp hi).1, zero_mul]
  linarith


section Plane

/-- Convert linear forms to the coordinates used in the explicit plane fields. -/
def covector (L : Forms V) (i : V) : Plane := (L i (1,0), L i (0,1))

omit [DecidableEq V] [Fintype V] in
theorem covector_eval (L : Forms V) (i : V) (v : Plane) :
    Heat.eval (covector L i) v = L i v := by
  have he : v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) = v := by
    ext <;> simp
  conv_rhs => rw [← he, map_add, map_smul, map_smul]
  simp only [Heat.eval, covector, smul_eq_mul]
  ring

omit [DecidableEq V] [Fintype V] in
theorem edge_det {J : Type} [Fintype J] (G : Graph V J) (L : Forms V)
    (ht : Transverse G L) (e : J) :
    Heat.det (covector L (G.left e)) (covector L (G.right e)) ≠ 0 := by
  have hs : Function.Surjective (edgeMap G L e) := by
    have hu := isUnit_iff_ne_zero.mpr (ht e)
    simpa only [Function.Surjective, LinearMap.equivOfIsUnitDet_apply] using
      (LinearMap.equivOfIsUnitDet hu).surjective
  obtain ⟨u,hu⟩ := hs (1,0)
  obtain ⟨v,hv⟩ := hs (0,1)
  have he :
      Heat.det (covector L (G.left e)) (covector L (G.right e)) * Heat.det u v =
        Heat.det (edgeMap G L e u) (edgeMap G L e v) := by
    change _ = L (G.left e) u * L (G.right e) v - L (G.right e) u * L (G.left e) v
    simp_rw [← covector_eval]
    unfold Heat.det Heat.eval
    ring
  intro h
  rw [h, hu, hv] at he
  norm_num [Heat.det] at he

omit [DecidableEq V] [Fintype V] in
theorem joined_det {J : Type} [Fintype J] (G : Graph V J) (L : Forms V)
    (ht : Transverse G L) {r i : V} (hne : i ≠ r) (hj : Joined G r i) :
    Heat.det (covector L r) (covector L i) ≠ 0 := by
  obtain ⟨e,he⟩ := hj
  have hr : r ∈ ({G.left e,G.right e} : Set V) := by rw [← he]; simp
  have hi : i ∈ ({G.left e,G.right e} : Set V) := by rw [← he]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hi
  rcases hr with a|a <;> rcases hi with b|b
  · exact (hne (b.trans a.symm)).elim
  · rw [a,b]
    exact edge_det G L ht e
  · rw [a,b]
    intro h
    apply edge_det G L ht e
    unfold Heat.det at *
    nlinarith
  · exact (hne (b.trans a.symm)).elim

/-- Plane component of the vector field at a vertex of the star. -/
def field (L : Forms V) (r : V) (β : ℝ) (i : V) : Plane :=
  if i = r then Heat.row (covector L r) (R.α r + β)
  else Heat.col (covector L r) (covector L i) (R.α r + β) (R.α i + β)

/-- Induced velocity of all centres when the shift at i moves with speed −β. -/
def velocity (L : Forms V) (r : V) (β : ℝ) (i j : V) : ℝ :=
  L j (R.field L r β i) - if i = j then β else 0

omit [Fintype V] [Fintype D] in
theorem velocity_pair (L : Forms V) (r i : V) (β : ℝ) (hi : i ≠ r)
    (htr : Heat.det (covector L r) (covector L i) ≠ 0) :
    R.velocity L r β r r = R.α r ∧ R.velocity L r β i i = R.α i ∧
    R.velocity L r β r i + R.velocity L r β i r = 0 := by
  simp only [velocity, field, ite_true, ite_eq_right hi, ite_eq_right hi.symm,
    sub_zero, ← covector_eval]
  exact Heat.center_motion htr _ _ β

omit [Fintype V] [Fintype D] in
theorem velocity_path (L : Forms V) (r i : V) (β u : ℝ) (z : Plane) (y : V → ℝ) :
    center L (z + u • R.field L r β i) + (y - (u*β) • Pi.single i 1) =
      center L z + y + u • R.velocity L r β i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [center, velocity]
    ring
  · simp [center, velocity, Ne.symm hj]
    ring

/-- The row and column fields of §6.2 cancel the first variations P and the
mixed row-column terms simultaneously. V indexes the vertices of one star. -/
theorem cancel_plane (L : Forms V) (r : V) (β : ℝ)
    (hr : ∃ i, i ≠ r) (htr : ∀ i, i ≠ r → Heat.det (covector L r) (covector L i) ≠ 0)
    {t : ℝ} (ht : 0 < t) (z : Plane) (y : V → ℝ)
    (hE : ∀ᶠ u in 𝓝 (R.mass t (center L z + y)), DifferentiableAt ℝ E u)
    (hD : DifferentiableAt ℝ (fderiv ℝ E) (R.mass t (center L z + y))) :
    (∑ i, t * deriv (fun u : ℝ => R.A E t
        (center L (z + u • R.field L r β i) + (y - (u*β) • Pi.single i 1)) i) 0) -
      t * deriv (fun u : ℝ => E (R.mass u (center L z + y))) t =
        R.α r * R.Q E t (center L z + y) r r +
          ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r,
            R.velocity L r β i j * R.Q E t (center L z + y) i j := by
  simp_rw [R.velocity_path]
  refine R.cancel_star E ht _ _ _ ?_ ?_ hE hD
  · intro j
    by_cases hj : j = r
    · subst j
      obtain ⟨i,hi⟩ := hr
      exact (R.velocity_pair L r i β hi (htr i hi)).1
    exact (R.velocity_pair L r j β hj (htr j hj)).2.1
  · intro j hj
    exact (R.velocity_pair L r j β hj (htr j hj)).2.2

end Plane
end Reference
end Entangled.ContinuousGrid
