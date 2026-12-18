module

public import Entangled.WindowMeasure
public import Entangled.ShiftReweight
public import Entangled.AtomPair

/-!
# The actual weighted graph integral of §2.2

As in the manuscript the distinguished edge and the cutoff are chosen
before integration. We package the parameters so the graph lemmas of §3
can use a single measure. The outer measure includes the local normalizer.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transfer
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}

structure WindowData (G : Graph V E) (P : Set V) (L : Forms V) (n m : ℕ) where
  e : E
  τ : ℝ
  cutoff : τ ∈ Ioc (0:ℝ) 1
  U : E → Fin (m+1) × Fin (m+1) → ℂ
  unit : ∀ i x, ‖U i x‖ ≤ 1
  real : ∀ i x, (U i x).im = 0

namespace WindowData
variable (D : WindowData G P L n m)

def K := 4 / D.τ^2

def weights (u : Parameter V) :=
  coneWeights G D.e D.U n (center L u.2.2 + u.2.1)
    (positiveScale_pos u.1) D.cutoff D.unit

def graph (u : Parameter V) : Atom.Triangle.Local G D.e (Fin (m+2)) D.K (4^8) :=
  (D.weights u).toLocal P (positiveScale_pos u.1) D.unit le_rfl

def law (a b β : ℝ) : Measure (Parameter V) :=
  windowMeasure a b β (fun u => (D.weights u).mass)

omit [Fintype V] [DecidableEq V] in
theorem mass_measurable : Measurable (fun u : Parameter V => (D.weights u).mass) := by
  let J := {s : ℝ × (Fin 2 → ℝ) // 0 < s.1}
  let l (u : Parameter V) (i : V) := L i u.2.2 + u.2.1 i
  let q (u : Parameter V) : J := ⟨(positiveScale u.1, ![l u (G.left D.e), l u (G.right D.e)]),
    positiveScale_pos u.1⟩
  let f (z : J) := Cone.envelope (normalData n D.τ (shiftEnvelope D.U D.e)) z.val.1 z.val.2
  have hc := normal_control n (show D.τ ∈ Icc (0:ℝ) 1 from ⟨D.cutoff.1.le, D.cutoff.2⟩)
    (shiftEnvelope_bounds D.unit D.e)
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (hc.continuousAt_envelope z.property).comp continuousAt_subtype_val
  have hl (i : V) : Measurable (fun u => l u i) :=
    ((L i).continuous_of_finiteDimensional.measurable.comp measurable_snd.snd).fun_add
      ((measurable_pi_apply i).comp measurable_snd.fst)
  have hq : Measurable q := by
    apply Measurable.subtype_mk
    refine (positiveScale_measurable.comp measurable_fst).prodMk (Measurable.of_eval ?_)
    intro i
    fin_cases i
    · exact hl (G.left D.e)
    · exact hl (G.right D.e)
  exact hf.measurable.comp hq

/-- Converts the nested integral in RealWindows to the real, reweighted
form with the original distinguished kernel, before any spectral cuts. -/
theorem integral_eq {a : ℝ} (ha : 0 < a) (b β : ℝ) :
    (∫⁻ t in Ioc a b, shifted (fun t y => ∫⁻ z, ‖unitShiftTable n m G P L D.U t y z‖ₑ)
      β t * ENNReal.ofReal t⁻¹) =
      ∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β := by
  apply window_lintegral_reweight ha b β _
    (unitShiftTable_measurable n m G P L D.U).enorm _ D.mass_measurable
  intro u hu
  have ht := positiveScale_pos u.1
  have h := unitShiftTable_cone G D.e P L D.U n u.2.1 u.2.2 ht D.cutoff
    (le_refl D.K) D.unit D.real
  have hh : positiveScale u.1 = u.1 := ite_eq_left hu
  conv_lhs => rw [← hh]
  exact h

/-- The row energy includes the absolute exterior kernel when both
selected vertices miss the distinguished edge. -/
def row (r s : V) (u : Parameter V) : ℝ :=
  let d := D.graph u
  Atom.energy G d.μ (fun i a => (d.σ i a : ℂ)) (fun e x => (d.F e x : ℂ)) r s D.e

theorem pair_cost {r s : V} (hne : r ≠ s) (h : ¬ Joined G r s) (u : Parameter V) :
    ‖(D.graph u).value‖ ≤ (D.row r s u + D.row s r u) / 2 := by
  let d := D.graph u
  have hh := Atom.pair_estimate G d.μ (fun i a => (d.σ i a : ℂ))
    (fun e x => (d.F e x : ℂ)) d.nonneg
    (fun i a => by rw [Complex.norm_real, Real.norm_eq_abs]; exact d.mult i a)
    hne h D.e (fun f hf x => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact d.other f hf x)
  rw [d.value_complex, Complex.norm_real] at hh
  exact hh

/-- A single measure now handles both alternatives of the graph dichotomy.
The first test is a sum of two star squares. The second keeps the local
modulus for a selected triangle, with all other variables still present. -/
def VertexTests (a b β : ℝ) (R : ℝ≥0∞) : Prop :=
  (∀ r ∈ P, ∀ s ∈ P, r ≠ s → ¬ Joined G r s →
    (∫⁻ u, ENNReal.ofReal ((D.row r s u + D.row s r u) / 2) ∂D.law a b β) ≤ R) ∧
  (∀ r ∈ P, ∀ s ∈ P, ∀ t ∈ P, r ≠ s → r ≠ t → s ≠ t →
    Joined G r s → Joined G r t → Joined G s t →
    (∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β) ≤ R)

theorem bound (hP : Selected G P) {a b β : ℝ} (ha : 0 < a) {R : ℝ≥0∞}
    (h : D.VertexTests a b β R) :
    (∫⁻ t in Ioc a b, shifted (fun t y => ∫⁻ z, ‖unitShiftTable n m G P L D.U t y z‖ₑ)
      β t * ENNReal.ofReal t⁻¹) ≤ R := by
  rw [D.integral_eq ha]
  rcases selection_cases G P hP with
    ⟨r, hr, s, hs, hne, hns⟩ | ⟨r, hr, s, hs, t, ht, hrs, hrt, hst, h₁, h₂, h₃⟩
  · refine le_trans (lintegral_mono ?_) (h.1 r hr s hs hne hns)
    intro u
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (D.pair_cost hne hns u)
  · exact h.2 r hr s hs t ht hrs hrt hst h₁ h₂ h₃

end WindowData

variable [Nonempty E]

/-- Choose the same least-area edge and cutoff for every scale and center.
The area is that of the specified support, even when some entries vanish. -/
theorem realWindows_of_vertex_tests {c M k : ℝ} (hp : Selected G P)
    (h : ∀ n j : ℕ, 0 < n →
      let m := 2^j - 1
      ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
      ∀ D : WindowData G P L n m, (∀ i x, x ∉ S i → D.U i x = 0) →
      (∀ i, areas n m S D.e ≤ areas n m S i) →
      D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)) →
      ∀ β : ℝ, 1 < β → ∀ a b : ℝ, 0 < a → a ≤ b →
        D.VertexTests a b β (ENNReal.ofReal ((1+β)^c) *
          (ENNReal.ofReal M * ENNReal.ofReal (restrictedCost k (areas n m S))))) :
    RealWindows G P L c M k := by
  intro n j hn m S hs U hU hZ hreal β hβ a b ha hab
  let A := areas n m S
  have hpos (i : E) : 0 < A i := by
    have := Finset.card_pos.mpr (hs i)
    unfold A areas
    positivity
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty A
  have hmin (i : E) : A e ≤ A i := by
    rw [← he]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  let N := Finset.univ.sup' Finset.univ_nonempty A
  have hle : A e ≤ N := Finset.le_sup' A (Finset.mem_univ e)
  have he' := hpos e
  have hN := he'.trans_le hle
  have hτ : A e / (2 * N) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let D : WindowData G P L n m := ⟨e,_,hτ,U,hU,hreal⟩
  exact D.bound hp ha (h n j hn S hs D hZ hmin rfl β hβ a b ha hab)

end Entangled.ContinuousGrid
