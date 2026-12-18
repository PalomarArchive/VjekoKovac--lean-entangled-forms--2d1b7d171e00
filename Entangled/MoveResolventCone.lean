module

public import Entangled.MovePathEntries
public import Entangled.MoveResolventChange

/-!
# Resolvent motion on a regular Gaussian cone, in cell coordinates

The estimate includes differentiability of the measure variation
throughout a neighborhood of the weight parameter. This covers either
orientation, and includes the case of no ordinary arms.
-/

@[expose] public noncomputable section
namespace Entangled
open Motion Spectral Spectral.MoveDual Matrix Set Filter Topology

namespace Motion.Weights
variable {V D K : Type} [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {ν : V → D → ℝ} {τ : ℝ} (W : Weights V D ν τ)

/-- In particular, the inner derivative in the mixed estimate is
a derivative of a differentiable function near the base point. -/
theorem movingRare_insert (i j : V) (l : ℝ) (S : Matrix D D ℝ) (C : Matrix D K ℝ)
    (ht : small l Sᵀ) (z v : D → ℝ) (d : K → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (W.movingRare i j l S C z v d t)
      (W.M 0 * first l S C (W.inverseRatio i t) (W.directRatio j t) z v d) 0 := by
  filter_upwards [W.movingRare_eq i j l S C ht z v d, W.unit_near i j l S ht]
    with t he hu
  exact ((first_spec l S C _ _ z v d hu).const_mul (W.M 0)).congr_of_eventuallyEq he

end Motion.Weights

namespace ContinuousGrid

variable {V E J : Type} [Fintype E] [DecidableEq V] [Fintype J] [DecidableEq J]
    {m : ℕ} {t τ l : ℝ} {α : V → ℝ}
    (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ)
    (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t)

/-- The resolvent estimates of §4.3 for the explicit kernel
M U/(wᵢ wⱼ) and the measures γν, with one optional insertion
at each endpoint and one in the product of ordinary columns. -/
theorem cone_resolvent_entries (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (rev za zb : Bool) (v : J → V) (hv : ∀ k, v k ≠ G.left e ∧ v k ≠ G.right e)
    (q : Option J) (F : J → Fin (m+2) → Fin (m+2) → ℝ) (hF : ∀ j x y, |F j x y| ≤ 1) :
    let X := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    let i := if rev then G.right e else G.left e
    let j := if rev then G.left e else G.right e
    let T := fun x y => (shiftInput U e (if rev then (y,x) else (x,y))).re
    let μ := varianceMass n m α t p
    let a := pathSlice n m p ht hα i (if rev then zb else za)
    let b := pathSlice n m p ht hα j (if rev then za else zb)
    let c := pathAux n m p ht hα v q X
    let R := fun s u => X.M s * rarePotential l
      (X.normEdge i j (μ i) (μ j) T s (density a.z u) (density b.z u))
      (X.normBlock i (μ i) (pathColumns n m α t p v F) s (density a.z u) (density c.z u))
    (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ (R s) 0) ∧
    DifferentiableAt ℝ (fun s => R s 0) 0 ∧
    DifferentiableAt ℝ (fun s => deriv (R s) 0) 0 ∧
    |deriv (fun s => R s 0) 0| ≤ X.M 0 * (pathCost J l * X.e) ∧
    |deriv (fun s => deriv (R s) 0) 0| ≤ X.M 0 * (6 * pathCost J l * X.e) := by
  intro X i j T μ a b c R
  let W := coneWeights G e U n p ht hτ hU
  let S := if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α
  let C := massBlock (W.massAt α i) (fun k => W.massAt α (v k)) F
  let A := X.movingRare i j l S C a.z b.z c.z
  obtain ⟨_,hs,ha,hb,hc,hd⟩ :=
    cone_resolvent_motion G e U n p ht hτ hU hα h d hn hl hlb rev za zb v q F hF
  have he : ∀ᶠ s in 𝓝 (0:ℝ), A s =ᶠ[𝓝 0] R s := by
    have hS : S = X.normEdge i j (μ i) (μ j) T 0 1 1 :=
      pathMatrix_eq_normEdge G e U n p ht hτ hU h d α rev
    have hC : C = X.normBlock i (μ i) (pathColumns n m α t p v F) 0 1 1 :=
      massBlock_eq_normBlock G e U n p ht hτ hU h d α i v hv F
    unfold A
    rw [hS, hC]
    exact X.movingRare_entries i j l T _ (varianceMass_nonneg n m hα ht p i)
      (varianceMass_nonneg n m hα ht p j) a.z b.z c.z
  have h₀ : (fun s => A s 0) =ᶠ[𝓝 0] (fun s => R s 0) := he.mono fun _ h' => h'.eq_of_nhds
  have h₁ : (fun s => deriv (A s) 0) =ᶠ[𝓝 0] (fun s => deriv (R s) 0) :=
    he.mono fun _ h' => h'.deriv_eq
  refine ⟨?_, ha.congr_of_eventuallyEq h₀.symm, hb.congr_of_eventuallyEq h₁.symm, ?_, ?_⟩
  · filter_upwards [he, X.movingRare_insert i j l S C hs a.z b.z c.z] with s h' hd'
    exact hd'.differentiableAt.congr_of_eventuallyEq h'.symm
  · rw [← h₀.deriv_eq]
    exact hc
  · rw [← h₁.deriv_eq]
    exact hd

end ContinuousGrid
end Entangled
