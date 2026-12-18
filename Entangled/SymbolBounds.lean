module

public import Entangled.MixedDivision
public import Entangled.SymbolPiece
public import Entangled.FrequencyLimit

/-!
# Uniform Fourier piece bounds from coordinate cancellation

The cutoff is fixed. Division by the selected coordinates and the
seminorm estimates for the smooth quotient give constants depending on
the selected set. Taking a finite maximum makes both the order and
the constant uniform over the allowed selections, centers and scales.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory Classical
open scoped SchwartzMap

/-- All the frequency hypotheses of `spatialSeries_of_symbols` follow
from kernel admissibility and a fixed finite set of seminorms. -/
theorem symbolBounds_of_controlled (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (P : Set V) (φ : Family V) (B : ℝ), 0 ≤ B →
      Admissible P φ → Controlled φ d B → SymbolBounds P φ m (C * B) := by
  choose r A hA hpiece using (fun P : Finset V => symbolPiece_bounds P m)
  choose d D hD hfactor using (fun P : Finset V => fourier_factor P (r P))
  let C := Finset.univ.sup' Finset.univ_nonempty (fun P => A P * D P)
  have hc (P : Finset V) : A P * D P ≤ C :=
    Finset.le_sup' (fun s => A s * D s) (Finset.mem_univ P)
  refine ⟨Finset.univ.sup d, C, (mul_nonneg (hA ∅) (hD ∅)).trans (hc ∅), ?_⟩
  intro P φ B hb had hctl T hT
  filter_upwards with z
  let S := P.toFinset
  have hd : d S ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ S)
  obtain ⟨ψ, hψ, hψb⟩ := hfactor S (φ z T) B hb
    (fun k hk n hn => hctl k (hk.trans hd) n (hn.trans hd) z T hT)
    (fun i hi => had.cancel z T hT i (Set.mem_toFinset.mp hi))
  refine ⟨cutoff V, ψ, symbolPiece S ψ, cutoff_near V, hψ, symbolPiece_apply S ψ, ?_⟩
  intro j k hk n hn
  refine (hpiece S ψ (D S * B) (mul_nonneg (hD S) hb) hψb j k hk n hn).trans ?_
  rw [← mul_assoc (A S)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc S) hb) (by positivity)

end Entangled.Transfer
