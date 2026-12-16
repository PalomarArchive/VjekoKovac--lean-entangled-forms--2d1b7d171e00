module

public import Entangled.GridTriangle
public import Entangled.Energy

/-!
# Summing short modes against the grid path law

The measure at a path includes its normalizer. The resulting exterior
triangle bound takes only real finite-tree averages of Hessians as
hypotheses. The estimates on these averages remain separate.
-/

@[expose] public noncomputable section
namespace Entangled.Grid.Data
open Finset MeasureTheory Atom.Triangle
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {q : ℕ} (D : Data G q)

section PathMeasure

variable [MeasurableSpace (Path V q)]

def generationLaw : ℕ → Path V q → Measure (Path V q)
  | 0, p => ENNReal.ofReal (D.M p) • Measure.dirac p
  | n+1, p => ∑ d, ENNReal.ofReal (D.w p d) • generationLaw n (d :: p)

def treeLaw : Measure (Path V q) :=
  ∑ n ∈ Finset.range D.N, D.generationLaw n []

variable [MeasurableSingletonClass (Path V q)]

theorem generationLaw_integral (g : Path V q → ℝ≥0∞) (n : ℕ) (p : Path V q) :
    (∫⁻ x, g x ∂D.generationLaw n p) =
      average D.w (fun x => ENNReal.ofReal (D.M x) * g x) n p := by
  induction n generalizing p with
  | zero =>
    rw [generationLaw, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, average]
  | succ n ih =>
    rw [generationLaw, lintegral_finsetSum_measure, average]
    exact sum_congr rfl fun d _ => by rw [lintegral_smul_measure, smul_eq_mul, ih]

theorem treeLaw_integral (g : Path V q → ℝ) (hg : ∀ p, 0 ≤ g p) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂D.treeLaw) =
      ENNReal.ofReal (sumCost D.w D.N (fun p => D.M p * g p)) := by
  have hm (p : Path V q) := D.τ_pos.le.trans (D.M_bounds p).1
  have hf (p : Path V q) := mul_nonneg (hm p) (hg p)
  rw [treeLaw, lintegral_finsetSum_measure, sumCost,
    ENNReal.ofReal_sum_of_nonneg (fun n _ => level_nonneg D.w D.law.nonneg _ hf n [])]
  refine sum_congr rfl fun n _ => ?_
  rw [generationLaw_integral, ← average_ofReal D.w D.law.nonneg _ hf]
  simp_rw [fun p => ENNReal.ofReal_mul (hm p)]

end PathMeasure

variable {r s t : V} (ha : Apart G D.e r s t)

theorem stars_nonneg (p : Path V q) {δ : ℝ} (hd : 0 < δ) :
    0 ≤ (D.exterior ha p).stars δ := by
  have hc : 0 ≤ cap V 1 := by simp [cap]
  simp only [Modes.TriangleData.stars, Modes.Star.cost, Spectral.rowHessian]
  repeat' first | apply Spectral.gramHessian_nonneg hd | apply add_nonneg | apply mul_nonneg hc

/-- The factor 32 comes from the three changes of edge at a single band.
The geometric series depends only on the exponent of the budget. -/
theorem exterior_estimate (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    {R P : ℝ} (hR : 0 ≤ R) (hP : 1 ≤ P) (k : ℕ) (δ : ℕ → ℝ)
    (hd : ∀ n, 0 < δ n)
    (hδ : ∀ n : ℕ, D.K * δ n ≤ ((1/2)^n / 2)^2)
    (hs : ∀ n : ℕ, sumCost D.w D.N (fun p => D.M p * (D.exterior ha p).stars (δ n))
      ≤ R * (P + n)^k) :
    D.cost ≤ 32 * R * P^k * ∑' n, Entangled.Triangle.geom k n := by
  let : MeasurableSpace (Path V q) := ⊤
  let : MeasurableSingletonClass (Path V q) := ⟨fun _ => trivial⟩
  have hh (n : ℕ) :
      (∫⁻ p, ENNReal.ofReal ((D.exterior ha p).stars (δ n)) ∂D.treeLaw)
        ≤ ENNReal.ofReal (R * (P + n)^k) := by
    rw [treeLaw_integral _ _ (fun p => D.stars_nonneg ha p (hd n))]
    exact ENNReal.ofReal_le_ofReal (hs n)
  have he := Modes.short_modes D.treeLaw (D.exterior ha) (l := 1)
    zero_lt_one (by simp [cap]) hR hP k δ hd (fun n => by simpa using hδ n)
      (fun _ => (measurable_of_countable _).aemeasurable) hh
  simp only [Real.enorm_eq_ofReal_abs] at he
  rw [treeLaw_integral _ _ (fun p => abs_nonneg _), ← cost_exterior D ha hrs hrt hst] at he
  simp only [cap, one_pow, mul_one] at he
  have hg : 0 ≤ ∑' n, Entangled.Triangle.geom k n :=
    tsum_nonneg fun n => by unfold Entangled.Triangle.geom; positivity
  have hp := zero_lt_one.trans_le hP
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

end Entangled.Grid.Data
