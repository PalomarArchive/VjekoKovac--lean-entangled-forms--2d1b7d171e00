module

public import Entangled.PlaneRegularMoment
public import Entangled.PlaneColumnJet
public import Entangled.PlaneColumnInactive

/-!
# Entry derivatives in the orthonormal Gaussian basis

The same enlarged reference density bounds all coefficients of
a two-direction square root. The mixed first directions are allowed
to coincide. A second centre derivative is a single mass insertion.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (r : V) (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (F : Functional V m)

variable {t : ℝ} (hn : 0 < n) (ht : 0 < t) (p : V → ℝ)

include hn ht

omit [Fintype V] in
theorem jet_first (j k i : V) (x : Fin (m+2)) :
    let R := (D.model r β hα F).R (t,p)
    Column.Jet (fun s u => Real.sqrt (R.mass t p i x +
      s * (t * R.first t p j i x) + u * (t * R.first t p k i x)))
        (rootCost D.τ * Real.sqrt (enlargedMass n m t (p i) x)) := by
  obtain ⟨hb,hf,_,hq⟩ := coneData_roots n (G.left D.e) (G.right D.e) ht p D.cutoff
    (shiftEnvelope_bounds D.unit D.e) hα i x
  exact Column.Jet.root (D.model_mass_pos r β hα F hn ht p i x) hb (hf j) (hf k) (hq j k)

omit [Fintype V] in
theorem jet_second (j i : V) (x : Fin (m+2)) :
    let R := (D.model r β hα F).R (t,p)
    Column.Jet (fun s u => Real.sqrt (R.mass t p i x +
      s * 0 + u * (t^2 * R.second t p j i x)))
        (rootCost D.τ * Real.sqrt (enlargedMass n m t (p i) x)) := by
  obtain ⟨hb,_,hs,_⟩ := coneData_roots n (G.left D.e) (G.right D.e) ht p D.cutoff
    (shiftEnvelope_bounds D.unit D.e) hα i x
  have hp := mul_nonneg (rootCost_nonneg D.τ)
    (Real.sqrt_nonneg (enlargedMass n m t (p i) x))
  exact Column.Jet.root (D.model_mass_pos r β hα F hn ht p i x) hb
    (by simpa only [zero_div, abs_zero] using hp) (hs j)
    (by simpa only [zero_mul, zero_div, abs_zero] using hp)

end Entangled.ContinuousGrid.WindowData
