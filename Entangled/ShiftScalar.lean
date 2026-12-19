module

public import Entangled.ShiftChain

/-!
# The scalar single-edge functional

For a single bounded real edge, the elementary functional from §4.1 is
quadratic in the row masses and affine in the column masses. We identify
its Fréchet second variations with the quantities used in §6.2.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference

variable {V D : Type} [Fintype D]

/-- Row square summed against the column measure. -/
def scalar (r i : V) (K : D → D → ℝ) (X : V → D → ℝ) : ℝ :=
  ∑ b, X i b * (∑ a, X r a * K a b)^2

variable [Fintype V]

theorem scalar_smooth (r i : V) (K : D → D → ℝ) :
    ContDiff ℝ 2 (scalar r i K) := by
  unfold scalar
  fun_prop

/-- Identify the diagonal second differential from the coefficients on a line. -/
theorem ray_quadratic {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X → ℝ) (hE : ContDiff ℝ 2 E) (x v : X) (L H : ℝ)
    (h : ∀ s : ℝ, E (x + s • v) = E x + s * L + s^2 * H) :
    fderiv ℝ (fderiv ℝ E) x v v = 2 * H := by
  have he := hE.differentiable (by norm_num)
  have hd := (hE.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hr (s : ℝ) : HasDerivAt (fun u : ℝ => x + u • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have hf : (fun s : ℝ => fderiv ℝ E (x + s • v) v) =
      fun s => L + 2*s*H := by
    funext s
    have d := (he _).hasFDerivAt.comp_hasDerivAt s (hr s)
    have d' : HasDerivAt (fun u : ℝ => E (x + u • v)) (L + 2*s*H) s := by
      simp_rw [h]
      simpa using (((hasDerivAt_id' s).mul_const L).const_add (E x)).fun_add
        (((hasDerivAt_id' s).fun_pow 2).mul_const H)
    exact d.unique d'
  have dd := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hr 0) (by simp)
  have dd' := dd.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hx : HasDerivAt (fun s : ℝ => fderiv ℝ E (x + s • v) v)
      (fderiv ℝ (fderiv ℝ E) x v v) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using dd'
  rw [hf] at hx
  simpa using hx.unique ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const H).const_add L)

theorem scalar_row (r i : V) (K : D → D → ℝ) (X Y : V → D → ℝ)
    (hi : ∀ a, Y i a = 0) :
    fderiv ℝ (fderiv ℝ (scalar r i K)) X Y Y =
      2 * ∑ b, X i b * (∑ a, Y r a * K a b)^2 := by
  let L := ∑ b, X i b * (2 * (∑ a, X r a * K a b) * (∑ a, Y r a * K a b))
  apply ray_quadratic _ (scalar_smooth r i K) X Y L
  intro s
  unfold scalar L
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, mul_zero, add_zero,
    add_mul, mul_assoc s, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem scalar_column (r i : V) (K : D → D → ℝ) (X Y : V → D → ℝ)
    (hr : ∀ a, Y r a = 0) :
    fderiv ℝ (fderiv ℝ (scalar r i K)) X Y Y = 0 := by
  let L := ∑ b, Y i b * (∑ a, X r a * K a b)^2
  refine (ray_quadratic _ (scalar_smooth r i K) X Y L 0 ?_).trans (mul_zero _)
  intro s
  unfold scalar L
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, mul_zero, add_zero,
    add_mul, mul_assoc s, Finset.sum_add_distrib, ← Finset.mul_sum]


variable [DecidableEq V] (R : Reference V D)

/-- The column second variation vanishes for a scalar edge. -/
theorem scalar_Q_column {r i : V} (hne : r ≠ i) (K : D → D → ℝ)
    (t : ℝ) (p : V → ℝ) :
    R.Q (scalar r i K) t p i i = 0 := by
  rw [Q, scalar_column r i K _ _ (by intro a; simp [first, hne]), mul_zero]

theorem scalar_Q_row {r i : V} (hne : r ≠ i) (K : D → D → ℝ)
    (t : ℝ) (p : V → ℝ) :
    R.Q (scalar r i K) t p r r =
      2 * ∑ b, R.mass t p i b * (∑ a, t * R.first t p r r a * K a b)^2 := by
  rw [Q, scalar_row r i K _ _ (by intro a; simp [first, hne.symm]), ← mul_assoc,
    mul_comm (t^2), mul_assoc]
  simp_rw [mul_assoc t, ← Finset.mul_sum, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Realization on a grid with fixed reweighting factors γ and prescribed
positive variance parameters. -/
def grid (n m : ℕ) (γ : V → Fin (m+2) → ℝ) (α : V → ℝ)
    (hα : ∀ i, 0 < α i) : Reference V (Fin (m+2)) where
  μ := fun _ a => cellMeasure n m a
  le := fun _ _ => MeasureTheory.Measure.restrict_le_self
  γ := γ
  α := α
  pos := hα

/-- At the variance switch the diagonal Hessian at the row is exactly
twice the scalar row square in the second test. The masks here have their original
normalization. -/
theorem scalar_Q_shift (n m : ℕ) (γ : V → Fin (m+2) → ℝ) (α : V → ℝ)
    (hα : ∀ j, 0 < α j) {P : Set V} {r i : V} (hne : r ≠ i)
    (hr : r ∈ P) (har : α r = 1) (hai : α i = 2)
    (K : Fin (m+2) → Fin (m+2) → ℝ) {t : ℝ} (ht : 0 < t) (p : V → ℝ) :
    (grid n m γ α hα).Q (scalar r i K) t p r r =
      2 * ∑ b, (γ i b * shiftMass n m t (p i) b) *
        (∑ a, (γ r a * shiftMass n m t (p r) a) * shiftMask n m P t (p r) r a * K a b)^2 := by
  rw [scalar_Q_row _ hne]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun b _ => ?_)
  have he (a : Fin (m+2)) :
      t * (grid n m γ α hα).first t p r r a =
        -((γ r a * shiftMass n m t (p r) a) * shiftMask n m P t (p r) r a) := by
    simp only [first, ite_true, grid, har, one_mul]
    rw [mul_assoc (γ r a), shiftMass_mul_mask n m P ht, shiftWeight_cell n m ht _ r hr a]
    ring
  simp only [he, neg_mul, Finset.sum_neg_distrib, neg_sq]
  simp only [mass, grid, hai, shiftMass_cell]


/-- For a star with a single column vertex, the fixed-weight part of the
differential identity consists solely of the nonnegative row term when
the cell weights are nonnegative. The index type here is the two endpoints
inside an arbitrary graph. -/
theorem scalar_plane (L : Forms V) {r i : V} (hne : r ≠ i)
    (hpair : ∀ j, j ≠ r → j = i) (htr : Heat.det (covector L r) (covector L i) ≠ 0)
    (β : ℝ) (K : D → D → ℝ) {t : ℝ} (ht : 0 < t) (z : Plane) (y : V → ℝ) :
    (∑ j, t * deriv (fun u : ℝ => R.A (scalar r i K) t
        (center L (z + u • R.field L r β j) + (y - (u*β) • Pi.single j 1)) j) 0) -
      t * deriv (fun u : ℝ => scalar r i K (R.mass u (center L z + y))) t =
        R.α r * R.Q (scalar r i K) t (center L z + y) r r := by
  have he : Finset.univ.erase r = {i} := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    exact ⟨hpair j, fun h => h ▸ hne.symm⟩
  have hs := scalar_smooth r i K
  rw [R.cancel_plane _ L r β ⟨i,hne.symm⟩ (fun j hj => by rw [hpair j hj]; exact htr)
    ht z y (Filter.Eventually.of_forall (hs.differentiable (by norm_num)))
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _)]
  rw [he, Finset.sum_singleton, Finset.sum_singleton, R.scalar_Q_column hne,
    mul_zero, add_zero]

end Entangled.ContinuousGrid.Reference
