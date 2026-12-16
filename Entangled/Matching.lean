module

public import Entangled.Dyadic
public import Entangled.Variance
public import Entangled.Centered
public import Entangled.Uniform
public import Entangled.Energy
public import Entangled.Independence

@[expose] public section

/-!
# An all-generation estimate at the Hilbert space exponents

When the graph consists of two disjoint edges, conditional means factorize
inside each child. Cancellation removes the mean on both edges separately.
Cauchy–Schwarz and the variance identity then give constant one, uniformly
in every transition law. This specializes the nonadjacent-vertex strategy
of Sections 3 and 5, with a quadratic potential.
-/
noncomputable section
namespace Entangled
open MeasureTheory
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

def charge (G : Graph V E) (σ : Path V q → V → Fin q → ℂ)
    (F : E → Plane → ℂ) (t : Path V q) : ℝ :=
  ‖∫ x, graphProduct G F x * mask σ t x ∂boxMeasure t‖

theorem cost_eq (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square) :
    boxCost G σ F = fun t => ENNReal.ofReal (charge G σ F t) := by
  funext t
  have hint := (box_integrable G hq p hp F hF t).mul_bdd
    (measurable_mask σ t).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => (show ‖mask σ t x‖ ≤ 1 by
      simpa only [← ofReal_norm, ENNReal.ofReal_le_one] using mask_bound hq hs t x)))
  rw [boxCost, absIntegral, ite_eq_left hint, charge, ofReal_norm]

/-- Passing from two finite energy budgets to the absolute sum over the tree. -/
theorem sum_from_energy (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square)
    (a b : Path V q → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hc : ∀ t, charge G σ F t ^ 2 ≤ a t * b t)
    (A B : ℝ≥0∞) (hA : A ≠ ∞) (hB : B ≠ ∞)
    (h1 : ∀ N, ∑ n ∈ Finset.range N, level w n [] a ≤ A.toReal ^ 2)
    (h2 : ∀ N, ∑ n ∈ Finset.range N, level w n [] b ≤ B.toReal ^ 2) :
    dyadic G w σ F ≤ A * B := by
  have hpos : ∀ t, 0 ≤ charge G σ F t := fun _ => norm_nonneg _
  rw [dyadic, cost_eq G hq hp hs F hF, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  simp_rw [average_ofReal w hw.nonneg _ hpos]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => level_nonneg w hw.nonneg _ hpos n [])]
  refine (ENNReal.ofReal_le_ofReal (energy_sum w hw.nonneg _ _ _ ha hb hc N _ _
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (h1 N) (h2 N))).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA,
    ENNReal.ofReal_toReal hB]

theorem matching_bound (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) :
    dyadic G w σ F ≤ eLpNorm (F e) 2 square * eLpNorm (F f) 2 square := by
  classical
  have hset : Finset.univ = ({e,f} : Finset E) := by
    ext i
    simp [hall i]
  have hp : Holder (fun _ : E => (2 : ℝ)) := by
    constructor
    · intro; norm_num
    · rw [hset, Finset.sum_pair hne]; norm_num
  have hin : Inputs (fun _ => 2) F square := fun i => by simpa using hF i
  have hprod (x : V → ℝ) : graphProduct G F x = F e (edge G e x) * F f (edge G f x) := by
    rw [graphProduct, hset, Finset.prod_pair hne]
  have hi (u : Path V q) : (∫ x, graphProduct G F x ∂boxMeasure u) =
      mean G e (F e) u * mean G f (F f) u := by
    simp_rw [hprod]
    exact disjoint_edge_integral G hq u e f hd (F e) (F f)
      (box_edge_memLp G hq e (hF e) u).aemeasurable
      (box_edge_memLp G hq f (hF f) u).aemeasurable
  let en (i : E) (t : Path V q) :=
    ∑ d, w t d * ‖mean G i (F i) (d :: t) - mean G i (F i) t‖^2
  have hnn (i : E) (t : Path V q) : 0 ≤ en i t :=
    Finset.sum_nonneg fun d _ => mul_nonneg (hw.nonneg t d) (sq_nonneg _)
  refine sum_from_energy G hq hp w hw hs F hin (en e) (en f) (hnn e) (hnn f) ?_
    _ _ (hF e).ne (hF f).ne (variance_sum G hq w hw e (F e) (hF e))
    (variance_sum G hq w hw f (F f) (hF f))
  intro t
  rw [charge, integral_mask_split hq σ t G F (fun d => box_integrable G hq _ hp F hin _)]
  simp_rw [hi, Finset.smul_sum]
  unfold en
  rw [variance_uniform G hq w hw e (F e) (hF e), variance_uniform G hq w hw f (F f) (hF f)]
  exact centered_CS G P hP σ hs t e f (fun d => mean G e (F e) (d :: t))
    (fun d => mean G f (F f) (d :: t))
    (fun hl hr => mean_child_eq G hq e (F e) (hF e) t hl hr)
    (fun hl hr => mean_child_eq G hq f (F f) (hF f) t hl hr)
    (mean G e (F e) t) (mean G f (F f) t)

theorem matching (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f)
    (hd : Disjoint ({G.left e, G.right e} : Set V) {G.left f, G.right f})
    (q : ℕ) : TheoremOne G q (fun _ => 2) := by
  classical
  intro hq _
  refine ⟨1, zero_le_one, ?_⟩
  intro P hP w hw σ hs F hF
  have hset : Finset.univ = ({e,f} : Finset E) := by
    ext i
    simp [hall i]
  rw [normProduct, hset, Finset.prod_pair hne, ENNReal.ofReal_one, one_mul]
  have hF' : ∀ i, MemLp (F i) 2 square := fun i => by simpa using hF i
  simpa using matching_bound G e f hne hall hd hq P hP w hw σ hs F hF'

end Entangled
