module

public import Entangled.ShiftCells
public import Entangled.GridTransfer
import Mathlib.Analysis.Convolution

/-!
# Projection of a shifted edge onto the centre plane

For fixed shifts and scale, integrating the two incident cell masses in
the centre gives the area of that cell times the inverse determinant,
as in §2.1. The proof allows two different unit-mass densities. This
also covers variance changes and the enlarged densities of §6.1.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set
open scoped ENNReal

/-- Average a translated density over an interior cell, then integrate
in the centre. The exterior cell has infinite length and is excluded. -/
theorem fibre_projection (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f)
    (h1 : (∫ x, f x) = 1) (a : Fin (m+2)) (ha : a ≠ 0) :
    Integrable (fun p => ∫ x, fibre n m f p a x) ∧
    (∫ p, ∫ x, fibre n m f p a x) = volume.real (symbol n m ⁻¹' {a}) := by
  let s := symbol n m ⁻¹' {a}
  have hs : MeasurableSet s := symbol_measurable n m (measurableSet_singleton a)
  have hsub : s ⊆ Ico (-(n:ℝ)) n := by
    intro x hx
    by_contra hn
    have hh : symbol n m x = a := hx
    exact ha (hh.symm.trans (ite_eq_right hn))
  have hvol : volume s < ∞ :=
    lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  have hi : Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hvol.ne)
  let F (p x : ℝ) := s.indicator (1 : ℝ → ℝ) x * f (x-p)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h := hi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.comp_neg
    change Integrable (fun u : ℝ × ℝ => F u.1 u.2) _
    simpa only [F, ContinuousLinearMap.mul_apply', neg_sub] using h
  have he (p x : ℝ) : fibre n m f p a x = F p x := by
    by_cases hx : symbol n m x = a <;> simp [s, fibre, F, hx]
  simp_rw [he]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  simp_rw [F, integral_const_mul, integral_sub_left_eq_self f volume, h1, mul_one]
  exact integral_indicator_one hs

/-- Product of the lengths of any two interior cells in the same mesh. -/
theorem symbol_pair_area (n m : ℕ) (hn : 0 < n) (a b : Fin (m+2)) (ha : a ≠ 0) (hb : b ≠ 0) :
    volume.real (symbol n m ⁻¹' {a}) * volume.real (symbol n m ⁻¹' {b}) =
      (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 := by
  obtain ⟨u, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
  obtain ⟨v, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hb
  have he : project n m ⁻¹' {(u,v)} ∩ box n =
      (symbol n m ⁻¹' {u.succ}) ×ˢ (symbol n m ⁻¹' {v.succ}) := by
    ext x
    by_cases hx : x.1 ∈ Ico (-(n:ℝ)) n <;> by_cases hy : x.2 ∈ Ico (-(n:ℝ)) n <;>
      simp [project, Grid.project, box, symbol, hx, hy, Prod.ext_iff, ha.symm, hb.symm]
  rw [← project_mass n m hn (u,v), measureReal_def, measureReal_def, measureReal_def,
    Measure.map_apply (project_measurable n m) (measurableSet_singleton _),
    Measure.restrict_apply (project_measurable n m (measurableSet_singleton _)),
    he, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]

variable {V E : Type} [Fintype E]

/-- Pull back a product of integrable functions under the two affine
centre coordinates of a transverse edge. -/
theorem edge_projection (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ) {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v) :
    let F (z : Plane) := u (L (G.left e) z + y (G.left e)) *
      v (L (G.right e) z + y (G.right e))
    Integrable F ∧ (∫ z, F z) =
      |(LinearMap.det (edgeMap G L e))⁻¹| * ((∫ x, u x) * ∫ x, v x) := by
  intro F
  let g (z : Plane) := edge G e (coord L 1 z y)
  let K (p : Plane) := u p.1 * v p.2
  have hg : Measurable g := (measurable_edge G e).comp ((measurable_center L).add_const _)
  have hm : Measure.map g volume = jac G L e • volume := affine_edge_map G L hL 1 y e
  have hi : Integrable K (Measure.map g volume) := by
    rw [hm, Measure.volume_eq_prod]
    exact (hu.mul_prod hv).smul_measure ENNReal.ofReal_ne_top
  have he : F = K ∘ g := by
    ext z
    simp [F, K, g, edge, coord, center]
  rw [he]
  refine ⟨(integrable_map_measure hi.1 hg.aemeasurable).mp hi, ?_⟩
  change (∫ z, K (g z)) = _
  rw [← integral_map hg.aemeasurable hi.1, hm, integral_smul_measure, jac,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, Measure.volume_eq_prod,
    show (∫ p, K p ∂volume.prod volume) = _ from integral_prod_mul u v]

/-- The area formula with possibly different integrable unit-mass
kernels at the two ends of the edge. -/
theorem fibre_pair_projection (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n)
    {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf1 : (∫ x, f x) = 1) (hg1 : (∫ x, g x) = 1)
    (a b : Fin (m+2)) (ha : a ≠ 0) (hb : b ≠ 0) :
    let F (z : Plane) :=
      (∫ x, fibre n m f (L (G.left e) z + y (G.left e)) a x) *
      (∫ x, fibre n m g (L (G.right e) z + y (G.right e)) b x)
    Integrable F ∧ (∫ z, F z) =
      |(LinearMap.det (edgeMap G L e))⁻¹| * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 := by
  obtain ⟨hu,hu'⟩ := fibre_projection n m hf hf1 a ha
  obtain ⟨hv,hv'⟩ := fibre_projection n m hg hg1 b hb
  obtain ⟨hi,he⟩ := edge_projection G L hL e y hu hv
  rw [hu', hv', symbol_pair_area n m hn a b ha hb] at he
  exact ⟨hi,he⟩

/-- Gaussian specialization for any two nonzero labels. The right
side is independent of the positive scale and the shift. -/
theorem shiftMass_projection (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (a b : Fin (m+2)) (ha : a ≠ 0) (hb : b ≠ 0) :
    let F (z : Plane) :=
      shiftMass n m t (L (G.left e) z + y (G.left e)) a *
      shiftMass n m t (L (G.right e) z + y (G.right e)) b
    Integrable F ∧ (∫ z, F z) =
      |(LinearMap.det (edgeMap G L e))⁻¹| * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 :=
  have hs : 0 < 2*t^2 := by positivity
  fibre_pair_projection G L hL e y n m hn (Heat.g_integrable hs) (Heat.g_integrable hs)
    (Heat.g_mass hs) (Heat.g_mass hs) a b ha hb

/-- Projection over the finite support chosen in the restricted estimate. -/
theorem shiftMass_support_projection (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) :
    let F (z : Plane) := ∑ a ∈ S e,
      shiftMass n m t (L (G.left e) z + y (G.left e)) a.1.succ *
      shiftMass n m t (L (G.right e) z + y (G.right e)) a.2.succ
    Integrable F ∧ (∫ z, F z) =
      |(LinearMap.det (edgeMap G L e))⁻¹| * areas n m S e := by
  intro F
  have hp (a : Fin (m+1) × Fin (m+1)) :=
    shiftMass_projection G L hL e y n m hn ht a.1.succ a.2.succ
      (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
  have hi (a) (_ha : a ∈ S e) := (hp a).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold F
  rw [integral_finsetSum _ hi]
  simp_rw [fun a => (hp a).2]
  rw [Finset.sum_const, nsmul_eq_mul, areas]
  ring

/-- Integrating the squared Hilbert–Schmidt norm of a single padded
input matrix gives the weighted counting measure of its entries. -/
theorem shiftMass_hs_projection (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (U : Fin (m+1) × Fin (m+1) → ℂ) :
    let F (z : Plane) := ∑ a, ∑ b,
      shiftMass n m t (L (G.left e) z + y (G.left e)) a *
      shiftMass n m t (L (G.right e) z + y (G.right e)) b * ‖pad m U a b‖ ^ 2
    Integrable F ∧ (∫ z, F z) = |(LinearMap.det (edgeMap G L e))⁻¹| *
      ((∑ x, ‖U x‖ ^ 2) * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2) := by
  intro F
  let H (x : Fin (m+1) × Fin (m+1)) (z : Plane) :=
    shiftMass n m t (L (G.left e) z + y (G.left e)) x.1.succ *
    shiftMass n m t (L (G.right e) z + y (G.right e)) x.2.succ
  have he : F = fun z => ∑ x, H x z * ‖U x‖ ^ 2 := by
    funext z
    unfold F
    rw [Fin.sum_univ_succ, Fintype.sum_prod_type]
    simp only [pad, Fin.cases_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    simp [H]
  have hp (x : Fin (m+1) × Fin (m+1)) :=
    shiftMass_projection G L hL e y n m hn ht x.1.succ x.2.succ
      (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
  have hi (x) (_hx : x ∈ Finset.univ) : Integrable (fun z => H x z * ‖U x‖ ^ 2) :=
    (hp x).1.mul_const _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const, show (∫ z, H x z) = _ from (hp x).2]
  ring

/-- The area estimate for a single bounded input supported in the chosen
finite set of grid cells. This bound is uniform over the positive scale,
the mesh and the shift, with the indicated dependence on the support. -/
theorem shiftMass_hs_bound (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : Fin (m+1) × Fin (m+1) → ℂ)
    (hU : ∀ x, ‖U x‖ ≤ 1) (hS : ∀ x, x ∉ S e → U x = 0) :
    (∫ z, ∑ a, ∑ b,
      shiftMass n m t (L (G.left e) z + y (G.left e)) a *
      shiftMass n m t (L (G.right e) z + y (G.right e)) b * ‖pad m U a b‖ ^ 2) ≤
      |(LinearMap.det (edgeMap G L e))⁻¹| * areas n m S e := by
  have h : (∑ x, ‖U x‖ ^ 2) ≤ ((S e).card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S e)) (fun x _ hx => by simp [hS x hx])]
    refine (Finset.sum_le_sum (s := S e) (fun x _ => pow_le_one₀ (norm_nonneg _) (hU x)
      (n := 2))).trans_eq ?_
    simp
  rw [(shiftMass_hs_projection G L hL e y n m hn ht U).2, areas]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (abs_nonneg _)

end Entangled.ContinuousGrid

