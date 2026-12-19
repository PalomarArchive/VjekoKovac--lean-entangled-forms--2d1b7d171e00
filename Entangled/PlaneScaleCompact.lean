module

public import Entangled.PlaneScalePsi
public import Mathlib.Analysis.Matrix.Normed

/-!
# Compact control of the scaled resolvent potential

The graph of the inverse on bounded pairs, with a bound on the inverse
itself, is closed. Its projection is compact. This avoids any choice
of continuously varying spectral bases. Local C² regularity on this
compact set gives uniform bounds for the function and both derivatives
in the matrix variables. These constants are only used for finiteness.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.PlaneRare
open Matrix Metric Set Finset
open scoped Matrix.Norms.Elementwise Topology

section General

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Joint smoothness implies continuous dependence of the derivatives
in the second argument. -/
theorem partial_derivative {f : ℝ → X → Y} {z : ℝ × X} {k : WithTop ℕ∞}
    (h : ContDiffAt ℝ (k + 1) (Function.uncurry f) z) :
    ContDiffAt ℝ k (fun y : ℝ × X => fderiv ℝ (f y.1) y.2) z := by
  refine ContDiffAt.fderiv (f := fun y : ℝ × X => f y.1) (g := Prod.snd) ?_
    contDiffAt_snd le_rfl
  exact h.comp (z,z.2) (f := fun w : (ℝ × X) × X => (w.1.1,w.2)) (by fun_prop)

theorem compact_fiber {f : ℝ → X → ℝ} {S : Set (ℝ × X)} (hc : IsCompact S)
    (hs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry f) z) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ : ℝ) (x : X), (ρ,x) ∈ S →
      ContDiffAt ℝ 2 (f ρ) x ∧ |f ρ x| ≤ A ∧
      (∀ u, |fderiv ℝ (f ρ) x u| ≤ A * ‖u‖) ∧
      (∀ u v, |fderiv ℝ (fderiv ℝ (f ρ)) x u v| ≤ A * ‖u‖ * ‖v‖) := by
  let g (ρ : ℝ) := fderiv ℝ (f ρ)
  have h₀ : ContinuousOn (Function.uncurry f) S :=
    fun z hz => (hs z hz).continuousAt.continuousWithinAt
  have h₁ (z : ℝ × X) (hz : z ∈ S) : ContDiffAt ℝ 1 (Function.uncurry g) z :=
    partial_derivative (k := 1) (f := f) ((hs z hz).of_le (by norm_num))
  have h₂ : ContinuousOn (fun z : ℝ × X => fderiv ℝ (g z.1) z.2) S := by
    intro z hz
    exact (partial_derivative (k := 0) (f := g) (by simpa using h₁ z hz)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn h₀
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (Function.uncurry g) S from
      fun z hz => (h₁ z hz).continuousAt.continuousWithinAt)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (f := fun z : ℝ × X => fderiv ℝ (g z.1) z.2) h₂
  let H := max 0 (max A (max B C))
  have ha : A ≤ H := le_max_of_le_right (le_max_left _ _)
  have hb : B ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hcc : C ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨H, le_max_left _ _, fun ρ x hx => ⟨?_,?_,fun u => ?_,fun u v => ?_⟩⟩
  · exact (hs _ hx).comp x (f := fun y => (ρ,y)) (by fun_prop)
  · exact (Real.norm_eq_abs _).symm.trans_le ((hA _ hx).trans ha)
  · rw [← Real.norm_eq_abs]
    exact ((g ρ x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hB _ hx).trans hb) (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    let L := fderiv ℝ (g ρ) x
    exact ((L u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((L.le_opNorm u).trans (mul_le_mul_of_nonneg_right ((hC _ hx).trans hcc)
        (norm_nonneg _))) (norm_nonneg _))

end General

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem res_bound {S : Matrix I J ℝ} {l : ℝ} (h : small l S) :
    ‖res l S‖ ≤ Real.sqrt (4 * energy (1 : Matrix I I ℝ)) := by
  have hc := res_energy h (1 : Matrix I I ℝ)
  rw [Matrix.mul_one] at hc
  refine (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr fun i j => ?_
  have hi : ∑ k, (res l S i k)^2 ≤ energy (res l S) :=
    single_le_sum (f := fun x => ∑ k, (res l S x k)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have hj : (res l S i j)^2 ≤ ∑ k, (res l S i k)^2 :=
    single_le_sum (f := fun k => (res l S i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hj.trans (hi.trans hc))

theorem Ψ_bound (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] (l B : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ : ℝ) (x : Matrix I J ℝ × Matrix I K ℝ),
      |ρ| ≤ B → ‖x‖ ≤ B → small l (ρ • x.1) →
      ContDiffAt ℝ 2 (Ψ l ρ) x ∧ |Ψ l ρ x| ≤ A ∧
      (∀ u, |fderiv ℝ (Ψ l ρ) x u| ≤ A * ‖u‖) ∧
      (∀ u v, |fderiv ℝ (fderiv ℝ (Ψ l ρ)) x u v| ≤ A * ‖u‖ * ‖v‖) := by
  let R₀ := Real.sqrt (4 * energy (1 : Matrix I I ℝ))
  let M (z : ℝ × (Matrix I J ℝ × Matrix I K ℝ)) := 1 - (l * z.1^2) • (z.2.1 * (z.2.1)ᵀ)
  let A := closedBall (0 : ℝ × (Matrix I J ℝ × Matrix I K ℝ)) B ×ˢ closedBall (0 : Matrix I I ℝ) R₀
  let T := A ∩ {y : (ℝ × (Matrix I J ℝ × Matrix I K ℝ)) × Matrix I I ℝ | M y.1 * y.2 = 1}
  have ht : IsCompact T := by
    refine IsCompact.inter_right ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) ?_
    exact isClosed_eq (f := fun y : (ℝ × (Matrix I J ℝ × Matrix I K ℝ)) × Matrix I I ℝ => M y.1 * y.2)
      (by unfold M; fun_prop) continuous_const
  have hs : IsCompact (Prod.fst '' T) := ht.image continuous_fst
  have hc (z : ℝ × (Matrix I J ℝ × Matrix I K ℝ)) (hz : z ∈ Prod.fst '' T) :
      ContDiffAt ℝ 2 (Function.uncurry (Ψ (I := I) (J := J) (K := K) l)) z := by
    obtain ⟨⟨z,N⟩,⟨_,h⟩,rfl⟩ := hz
    have hu : IsUnit (M z) := ⟨Units.mkOfMulEqOne _ N h, rfl⟩
    refine Ψ_smooth (l := l) (a := Prod.fst)
      (S := fun y : ℝ × (Matrix I J ℝ × Matrix I K ℝ) => y.2.1) (C := fun y : ℝ × (Matrix I J ℝ × Matrix I K ℝ) => y.2.2)
      contDiffAt_fst ?_ ?_ hu
    · exact fun i j => (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _
        (contDiffAt_fst.comp _ contDiffAt_snd)
    · exact fun i j => (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _
        (contDiffAt_snd.comp _ contDiffAt_snd)
  obtain ⟨A',ha,hb⟩ := compact_fiber hs hc
  refine ⟨A',ha,fun ρ x hρ hx h => hb ρ x ?_⟩
  refine ⟨((ρ,x),res l (ρ • x.1)),⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le hρ hx
  · rw [mem_closedBall, dist_zero_right]
    exact res_bound h
  · change (1 - (l * ρ^2) • (x.1 * x.1ᵀ)) * res l (ρ • x.1) = 1
    rw [← scaled_gram, res_left h]

end Entangled.Spectral.PlaneRare
