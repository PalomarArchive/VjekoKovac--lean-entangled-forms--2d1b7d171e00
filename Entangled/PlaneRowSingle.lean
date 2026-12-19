module

public import Entangled.PlaneRowScalar
public import Entangled.PlaneColumnEndpoint
public import Entangled.PlaneIBPQ

/-!
# Auxiliary single-edge heat budgets

A one-coordinate column may be indexed by D or by Unit → D. The two
matrices have literally the same Gram matrix. This equality holds as a
function of all masses, so both Hessians agree. In particular every
off-diagonal column term in the heat expression vanishes.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]

theorem potential_eq_gram (δ : ℝ) {F : Matrix D I ℝ} {G : Matrix D J ℝ}
    (h : F * Fᵀ = G * Gᵀ) : potential δ F = potential δ G := by
  have eq_eigen {X Y : Matrix D D ℝ} (he : X = Y) (p : X.IsHermitian) (q : Y.IsHermitian) :
      p.eigenvalues = q.eigenvalues := by subst Y; rfl
  have he : spectrumOf F = spectrumOf G :=
    eq_eigen h (gram_pos F).isHermitian (gram_pos G).isHermitian
  unfold potential
  rw [he]

theorem potential_unit (δ : ℝ) (μ : D → ℝ) (ν : Unit → D → ℝ) (K : Unit → D → D → ℝ) :
    potential δ (massBlock μ ν K) = potential δ (Atom.matrixOf μ (ν ()) (K ())) := by
  refine potential_eq_gram δ ?_
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.funUnique Unit D) _ _ fun k => ?_
  simp only [transpose_apply, massBlock, Matrix.of_apply, Fintype.prod_unique,
    Atom.matrixOf]
  rfl

end Entangled.Spectral

namespace Entangled.ContinuousGrid
open MeasureTheory Set Spectral Matrix Transport Column

namespace Reference
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (R : Reference V D) {t δ : ℝ} {p : V → ℝ} {r c : V}

theorem single_off (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x) (hc : c ≠ r)
    (hd : 0 < δ) (K : D → D → ℝ) (i j : V) (hi : i ≠ r) (hj : j ≠ r) (hne : i ≠ j) :
    R.Q (fun X => potential δ (Atom.matrixOf (X r) (X c) K)) t p i j = 0 := by
  let E := fun X : V → D → ℝ => potential δ (Atom.matrixOf (X r) (X c) K)
  have he (k l : V) (hl : l ≠ r) (hlc : l ≠ c) : R.Q E t p k l = 0 :=
    (R.inactive_of_ignore E t p k l (fun X Y h => by
      unfold E
      rw [h r hl.symm, h c hlc.symm])).2.1
  by_cases hjc : j = c
  · have hs : ContDiffAt ℝ 2 E (R.mass t p) := (R.trace_edge ht hm hc K).contDiffAt hd
    exact (R.Q_symmetric E p (t := t) (hs.eventually (by norm_num) |>.mono
      fun _ hh => hh.differentiableAt (by norm_num))
      ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) i j).trans
      (he j i hi (by rwa [← hjc]))
  exact he i j hj hjc

end Reference

namespace WindowData

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β M δ : ℝ} {r : V} {α : V → ℝ}
    (A : IncidentBlock G r Unit) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

omit [Fintype V] [DecidableEq V] in
theorem single_functional (δ : ℝ) (W : WeightData V (Fin (m+2))) :
    D.starFunctional A δ W = fun X =>
      potential δ (Atom.matrixOf (X r) (X (A.other ())) (D.starKernel A W ())) := by
  funext X
  exact potential_unit δ (X r) (fun j => X (A.other j)) _

theorem single_edge_diagonal (hn : 0 < n) (ha : 0 < a) (hβ : 0 < β) (hd : 0 < δ)
    (h : let T := D.model r β hα (D.starFunctional A δ)
         Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M) (k : V) :
    Diagonal (D.law a b β) (fun u => D.originalQ r hα (D.starFunctional A δ) β u k k) (2*M) := by
  let F := D.starFunctional A δ
  let T := D.model r β hα F
  have he := D.admissible_star A β hα hn hd
  refine D.diagonal_law r hα F ha hβ k
    (h.single_edge k (he.weightedQ_aesm ha b k k) ?_ ?_)
  · filter_upwards [scaledBase_pos ha b] with x hx i
    exact div_nonneg (mul_nonneg (he.nonneg x.1 (point L x.1 x.2).2 hx i)
      (shiftDensity_pos hβ _).le) hx.le
  · filter_upwards [scaledBase_pos ha b] with x hx i j hi hj hij
    let p := (point L x.1 x.2).2
    let R := T.R (x.1,p)
    have hz : R.Q (F (D.data (x.1,p))) x.1 p i j = 0 := by
      rw [show F = D.starFunctional A δ from rfl, D.single_functional A]
      exact R.single_off hx (D.model_mass_pos r β hα F hn hx p) (A.other_ne_row ())
        hd _ i j hi hj hij
    change (T.M (x.1,p) * R.Q (F (D.data (x.1,p))) x.1 p i j) *
      shiftDensity β x.2.2 / x.1 = 0
    rw [hz, mul_zero, zero_mul, zero_div]

end WindowData
end Entangled.ContinuousGrid
