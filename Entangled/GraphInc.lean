module

public import Entangled.GraphIncWeight

/-!
# Incidence data at a triangle meeting the distinguished edge

The vertices are ordered so r meets the edge and s does not. This
covers both high-mode regimes of §3.4. The value of the original
graph is exactly the charge before the three spectral cuts.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.Local

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    {G : Graph V E} {e : E} {r s t : V} {K B : ℝ} (d : Local G e D K B)

variable [Nonempty D] [DecidableEq D]
    (hr : touch G r e) (hs : ¬ touch G s e) (hrt : r ≠ t)

/-- Extract K exactly once, on X when the edge leaves the triangle
and on Z when the edge joins two triangle vertices. -/
def incidence : Modes.Incidence (d.inside hr s t) (B/K) where
  external := decide (¬ touch G t e)
  sx := if touch G t e then 1 else K
  sz := if touch G t e then K else 1
  scale := by split <;> simp
  one_vertex := by
    intro h
    exact ite_eq_right (of_decide_eq_true h)
  two_vertices := by
    intro h
    have ht : touch G t e := by simpa using h
    exact d.normal_schur hr ht hrt
  unit _ _ := rfl
  U := d.incU r s t
  D := diagonal (d.σ s)
  symm := diagonal_transpose _
  hy := by
    intro x y
    change block G d.σ d.normal s r t r x y = diagonal (d.σ s) *
      diagonal (d.incU r s t (x,y))
    rw [Matrix.diagonal_mul_diagonal]
    rfl
  w := d.incWeight r s t
  nonneg _ _ := abs_nonneg _
  upper := d.incWeight_le r s t
  weights := d.incWeight_sum hr hs t
  mask := by
    intro u
    change Modes.WeightedMask ((if touch G t e then 1 else K) •
      block G d.σ d.normal r s t r u.1 u.2) (d.incWeight r s t u) (cap V B)
    rw [d.normal_block_restore hr hs]
    refine ⟨_,rfl,fun a => ?_⟩
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (d.one.trans (le_cap V d.one)))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (d.incWeight_mask r s t u a) 2

theorem incidence_x (u : (V → D) × D) :
    (d.incidence hr hs hrt).x u = block G d.σ d.F r s t r u.1 u.2 :=
  d.normal_block_restore hr hs t u.1 u.2

theorem incidence_z :
    (d.incidence hr hs hrt).z = mat G d.μ d.F r t :=
  d.normal_third hr hrt

include hs in
theorem incidence_F (_hrt : r ≠ t) :
    (d.inside hr s t).F = mat G d.μ d.F s r :=
  d.normal_mat hs r

include hs in
theorem incidence_J (_hrt : r ≠ t) :
    (d.inside hr s t).J = mat G d.μ d.F s t :=
  d.normal_mat hs t

theorem incidence_W (_hs : ¬ touch G s e) (_hrt : r ≠ t) (u : (V → D) × D) :
    (d.inside hr s t).W u.1 u.2 = block G d.σ d.F t r s r u.1 u.2 :=
  d.normal_block_third hr s t u.1 u.2

omit [Nonempty D] [DecidableEq D] in
theorem normal_sum :
    K * (∑ x : V → D, (∏ i, d.μ i (x i) * d.σ i (x i)) *
      ∏ f, d.normal f (x (G.left f), x (G.right f))) = d.value := by
  classical
  rw [value, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ e), ← mul_assoc, d.normal_restore,
    ← mul_prod_erase _ (fun f => d.F f (x (G.left f), x (G.right f))) (mem_univ e)]
  congr 1
  exact prod_congr rfl fun f hf => congrFun (d.normal_except (mem_erase.mp hf).1) _

/-- The factor extracted from the bounded graph restores the unnormalized value. -/
theorem incidence_eq (hrs : r ≠ s) (hrt' : r ≠ t) (hst : s ≠ t) :
    (d.incidence hr hs hrt').charge = d.value := by
  rw [Modes.Incidence.charge, Modes.Incidence.scaled]
  change K * Modes.total (leftMass d.μ r s t r) (ρ d.μ r s t r)
    (coeff G d.σ d.normal r s t r) (block G d.σ d.normal r s t r)
    (block G d.σ d.normal s r t r) (block G d.σ d.normal t r s r)
    (mat G d.μ d.normal s r) (mat G d.μ d.normal s t) (mat G d.μ d.normal r t) = d.value
  rw [← factor_modes G d.μ d.σ d.normal d.nonneg hrs hrt' hst r, d.normal_sum]

end Entangled.Atom.Triangle.Local
