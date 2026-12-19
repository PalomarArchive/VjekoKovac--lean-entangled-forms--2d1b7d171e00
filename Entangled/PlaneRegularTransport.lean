module

public import Entangled.PlaneRegularProfile
public import Entangled.PlaneTransport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Applying the cone map to the smooth profiles

Use the joint Lipschitz bound on the weights for the time fundamental
theorem and spatial integration by parts. Differentiability of the
weights is needed only at regular points of the cone.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport
open Set Motion Filter
open scoped Topology NNReal

variable {V : Type} [DecidableEq V] {m : ℕ}

def pull (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (a b : V) (F : WeightData V (Fin (m+2)) × State V → ℝ) : Observable V :=
  fun x => F (coneData n τ U a b x.1,x.2)

variable [Fintype V] (n : ℕ) {τ t : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}
    {a b : V} {p : V → ℝ} {F : WeightData V (Fin (m+2)) × State V → ℝ}

theorem pull_diff (h : Regular n τ U t (p a) (p b))
    (hF : ContDiffAt ℝ 1 F (coneData n τ U a b (t,p),t,p)) :
    DifferentiableAt ℝ (pull n τ U a b F) ((t,p),(t,p)) :=
  by
    have hc : DifferentiableAt ℝ (fun x : State V × State V =>
        coneData n τ U a b x.1) ((t,p),(t,p)) :=
      (coneData_diff n (a := a) (b := b) (p := p) h).comp ((t,p),(t,p))
        (f := Prod.fst) differentiableAt_fst
    exact hF.differentiableAt_one.comp ((t,p),(t,p))
      (f := fun x : State V × State V => (coneData n τ U a b x.1, x.2))
      (hc.prodMk differentiableAt_snd)

omit [DecidableEq V] in
theorem point_C1 (L : Forms V) : ContDiff ℝ 1 (Function.uncurry (point L)) := by
  refine contDiff_fst.prodMk (ContDiff.add ?_ (by fun_prop))
  exact contDiff_pi.mpr fun i => (L i).toContinuousLinearMap.contDiff.comp
    (contDiff_fst.comp contDiff_snd)

variable (a b : V) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (hF : ∀ (t : ℝ) (p : V → ℝ), 0 < t →
      ContDiffAt ℝ 1 F (coneData n τ U a b (t,p),t,p)) (L : Forms V)

include hτ hU hF

private theorem pull_lip_at {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → State V) (x : X) (hf : ContDiffAt ℝ 1 f x) (ht : 0 < (f x).1) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K
      (fun y => pull n τ U a b F (f y,f y)) s := by
  let c := (f x).1/2
  obtain ⟨K,s,hs,hk⟩ := hf.exists_lipschitzOnWith
  let A := s ∩ {y | c ≤ (f y).1}
  have hA : A ∈ 𝓝 x := inter_mem hs
    (hf.continuousAt.fst.eventually (le_mem_nhds (half_lt_self ht)))
  have hc := (coneData_lipschitz n a b (Ioc_subset_Icc_self hτ) hU (half_pos ht)).comp
    (hk.mono (show A ⊆ s from inter_subset_left)) (fun _ hy => hy.2)
  have hg := hc.prodMk (hk.mono inter_subset_left)
  obtain ⟨B,u,hu,hB⟩ := (hF _ _ ht).exists_lipschitzOnWith
  have he := (hg.continuousOn.continuousAt hA).eventually hu
  refine ⟨_, _, inter_mem hA he, hB.comp (hg.mono inter_subset_left) ?_⟩
  exact fun _ hy => hy.2

theorem pull_lip (ht : 0 < t) : LocallyLipschitz (value L (pull n τ U a b F) t) :=
  fun x => pull_lip_at n a b hτ hU hF (point L t) x
    ((point_C1 L).contDiffAt.comp x (f := fun y => (t,y)) (by fun_prop)) ht

theorem pull_continuousOn :
    ContinuousOn (Function.uncurry (value L (pull n τ U a b F)))
      {x : ℝ × Space V | 0 < x.1} := by
  intro x hx
  obtain ⟨_,_,hs,h⟩ := pull_lip_at n a b hτ hU hF (Function.uncurry (point L)) x
    (point_C1 L).contDiffAt hx
  exact (h.continuousOn.continuousAt hs).continuousWithinAt

theorem pull_ac (x : Space V) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    AbsolutelyContinuousOnInterval (fun t => value L (pull n τ U a b F) t x) t₀ t₁ := by
  have hl : LocallyLipschitzOn (uIcc t₀ t₁) (fun t => value L (pull n τ U a b F) t x) := by
    intro t ht
    have hp : 0 < t := lt_of_lt_of_le (lt_min ht₀ ht₁) ht.1
    obtain ⟨K,s,hs,h⟩ := pull_lip_at n a b hτ hU hF (fun u => point L u x) t
      ((point_C1 L).contDiffAt.comp t (f := fun y => (y,x)) (by fun_prop)) hp
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨_,h⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact h.absolutelyContinuousOnInterval

end Entangled.ContinuousGrid.Transport
