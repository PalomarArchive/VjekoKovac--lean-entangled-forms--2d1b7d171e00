module

public import Entangled.PlaneColumnProduct
public import Entangled.PlaneColumnEndpoint
public import Entangled.PlaneJet
public import Entangled.PlaneGrowth

/-!
# Local domination from matrix variation estimates

The output bound is only for integrability, so its constant may
depend on the finite matrix dimensions and the regularization.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Column Spectral Transport Matrix
open scoped Matrix.Norms.Elementwise

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (r : V) (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    {δ K t : ℝ}

omit [Fintype V] in
theorem dominated_of_roots (F : Functional V m) (hn : 0 < n) (ht : 0 < t) (p : V → ℝ)
    {B : ℝ} (hb : 0 ≤ B)
    (h : let X := ((D.model r β hα F).R (t,p)).mass t p
         let f := F (D.data (t,p))
         ∀ (u v : V → Fin (m+2) → ℝ),
           Roots n m t p (rootCost D.τ) (fun s y => X + s • v + y • u) →
           |fderiv ℝ f X u| ≤ B ∧ |fderiv ℝ (fderiv ℝ f) X v u| ≤ B) :
    (D.model r β hα F).Dominated (t,p) B := by
  let T := D.model r β hα F
  let R := T.R (t,p)
  let f := F (D.data (t,p))
  let X := R.mass t p
  have hm : (D.data (t,p)).1 ≤ 1 :=
    (normal_bounds n (Ioc_subset_Icc_self D.cutoff) (shiftEnvelope_bounds D.unit D.e) ht _ _).2
  have hmul {x : ℝ} (hx : |x| ≤ B) : |(D.data (t,p)).1 * x| ≤ B := by
    rw [abs_mul, abs_of_pos (D.data_pos ht p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hx
  have hh (i j : V) := h (t • R.first t p i) (t • R.first t p j)
    (D.jet_first r β hα F hn ht p j i)
  refine ⟨hb, fun i => hmul ?_, fun i => hmul ?_, fun i j => hmul ?_⟩
  · have he := (hh i i).1
    rw [map_smul, smul_eq_mul] at he
    exact he
  · have he := (h (t^2 • R.second t p i) 0 (D.jet_second r β hα F hn ht p i)).1
    rw [map_smul, smul_eq_mul] at he
    exact he
  · have he := (hh i j).2
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at he
    exact he

theorem log_domination (hn : 0 < n) (hd : 0 < δ) (hk : 0 ≤ K)
    (A : ℝ → (V → ℝ) → ℝ)
    (G' : WeightData V (Fin (m+2)) → (V → Fin (m+2) → ℝ) → Matrix (Fin (m+2)) I ℝ)
    (ha : ∀ t p, 0 < t → A t p ∈ Icc (0:ℝ) 2)
    (had : D.Admissible r β hα (fun W X => potential δ (G' W X)))
    (hg : ∀ t p, 0 < t → ∀ X, Roots n m t p (rootCost D.τ) X →
      Jet (fun s y => G' (D.data (t,p)) (X s y)) (K * Real.sqrt (A t p))) :
    ∃ B : ℝ, ∀ t p, 0 < t →
      (D.model r β hα (fun W X => potential δ (G' W X))).Dominated (t,p) (B * A t p) := by
  let F : Functional V m := fun W X => potential δ (G' W X)
  obtain ⟨B,hb,hc⟩ := log_compose (X := V → Fin (m+2) → ℝ) (Fin (m+2)) I hd hk
  refine ⟨B, fun t p ht => D.dominated_of_roots r β hα F hn ht p
    (mul_nonneg hb (ha t p ht).1) ?_⟩
  intro X f u v hx
  have hs : ContDiffAt ℝ 2 (fun z => potential δ (G' (D.data (t,p)) z)) X :=
    (had.smooth t p ht).comp X (f := fun z => (D.data (t,p),z)) (by fun_prop)
  exact hc _ X u v _ (ha t p ht).1 (ha t p ht).2 hs (hg t p ht _ hx)

end Entangled.ContinuousGrid.WindowData
