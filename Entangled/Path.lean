module

public import Entangled.PathDigits
public import Entangled.ScalarBudget

/-!
# The two-edge path at all Hölder exponents

Section 5 uses the common-coordinate average of a convex functional on
each selected row. For two leaves the logarithmic scalar potential suffices.
At fixed shared coordinate, we first reveal its digit and then use the
pair laws for the two leaves. Their conditional digits can be correlated.
The resulting bound depends on the smaller support, up to one logarithm.
The restricted-to-strong argument of §2 then applies.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory
open scoped ENNReal

namespace PathDigits

variable {V E : Type} {q : ℕ}

def ψ (c : ℝ) (j k : V) (F H : SimpleFunc Plane ℂ) (t : Path V q) (x : ℝ) : ℝ :=
  scalarPotential (q:ℝ) c (density j F t x) (rowMean j F t x) (rowMean k H t x)

def test (j k : V) (F H : SimpleFunc Plane ℂ)
    (σ : Path V q → V → Fin q → ℂ) (t : Path V q) (x : ℝ) : ℝ :=
  ‖modulated j F σ t x‖ * ‖modulated k H σ t x‖

theorem simple_mem (F : SimpleFunc Plane ℂ) : MemLp F 2 square := by
  have := square_prob
  exact F.memLp_of_isFiniteMeasure _ _

theorem test_int (hq : 2 ≤ q) (i j k : V) (F H : SimpleFunc Plane ℂ)
    (σ : Path V q → V → Fin q → ℂ) (P : Set V) (hs : Signs P σ)
    (t : Path V q) : Integrable (test j k F H σ t) (μ i t) :=
  (row_memLp hq i j F (simple_mem F) σ P hs t).norm.integrable_mul
    (row_memLp hq i k H (simple_mem H) σ P hs t).norm

theorem q_ge_one (hq : 2 ≤ q) : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)

theorem ψ_nonneg (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c)
    (j k : V) (F H : SimpleFunc Plane ℂ) (t : Path V q) (x : ℝ) :
    0 ≤ ψ c j k F H t x :=
  scalar_lower (q_ge_one hq) hc (density_nonneg j F t x) _ _

theorem ψ_upper (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j k : V)
    (F H : SimpleFunc Plane ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (hH : ∀ z, ‖H z‖ ≤ 1)
    (t : Path V q) (x : ℝ) :
    ψ c j k F H t x ≤
      (scalarCost q * Real.log (4/c)) * density j F t x + (2*c) * density k H t x :=
  scalar_upper (q_ge_one hq) hc hc1 (density_le hq j F hF t x) (mean_le j F t x)
    (mean_le k H t x) (density_le hq k H hH t x)

theorem ψ_int (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (i j k : V)
    (F H : SimpleFunc Plane ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (hH : ∀ z, ‖H z‖ ≤ 1)
    (s t : Path V q) : Integrable (ψ c j k F H s) (μ i t) := by
  have hm : Measurable (ψ c j k F H s) := (measurable_scalarPotential _ _).comp
    ((density_meas hq j F s).prodMk ((mean_meas hq j F s).prodMk (mean_meas hq k H s)))
  have ha := (density_int hq i j F hF s t).const_mul (scalarCost q * Real.log (4/c))
  have hb := (density_int hq i k H hH s t).const_mul (2*c)
  refine (ha.add hb).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (ψ_nonneg hq hc j k F H s x)]
  exact ψ_upper hq hc hc1 j k F H hF hH s x

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- At each shared coordinate, even after revealing the shared digit,
the two modulated leaf factors are bounded by the Bellman increment. -/
theorem conditional_step (G : Graph V E) (hq : 2 ≤ q) (w : Path V q → Digit V q → ℝ)
    (hw : Law G w) (i j k : V) (hij : Joined G i j) (hik : Joined G i k)
    (F H : SimpleFunc Plane ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (hH : ∀ z, ‖H z‖ ≤ 1)
    (σ : Path V q → V → Fin q → ℂ) (P : Set V) (hs : Signs P σ)
    (hj : j ∈ P) (hk : k ∈ P) {c : ℝ} (hc : 0 < c)
    (t : Path V q) (l : Fin q) (x : ℝ) :
    test j k F H σ t x ≤
      (∑ d, cond i (w t) l d * ψ c j k F H (d :: t) x) - ψ c j k F H t x := by
  have hb (s : Path V q) : ‖rowMean k H s x‖ ≤ 1 :=
    (mean_le k H s x).trans (density_le hq k H hH s x)
  refine scalar_step (cond i (w t) l) (cond_nonneg i (w t) (hw.nonneg t) l)
    (cond_prob G w hw i j hij t l)
    (fun d => density j F (d :: t) x) (fun d => rowMean j F (d :: t) x)
    (fun d => rowMean k H (d :: t) x) (q_ge_one hq) hc (mean_le j F t x) (hb t)
    (fun d => mean_le j F (d :: t) x) (fun d => hb _) (density_child_le hq j F hF t x)
    (cond_integrate G hq w hw i j hij t l _ (leaf_int hq j F hF t x).norm)
    (cond_integrate G hq w hw i j hij t l _ (leaf_int hq j F hF t x))
    (cond_integrate G hq w hw i k hik t l _ (leaf_int hq k H hH t x)) ?_
  unfold test
  rw [mul_pow]
  have h₁ := modulated_variance G hq w hw i j hij F hF σ P hs hj t l x
  have h₂ := modulated_variance G hq w hw i k hik H hH σ P hs hk t l x
  exact mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁)

/-- The absolute box integral is controlled by the product of the two leaf
responses averaged over the shared coordinate. -/
theorem box_le (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ g, g = e ∨ g = f) (hshare : G.left e = G.left f)
    (hq : 2 ≤ q) (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → SimpleFunc Plane ℂ) (t : Path V q) :
    charge G σ (fun g => F g) t ≤
      ∫ x, test (G.right e) (G.right f) (F e) (F f) σ t x ∂μ (G.left e) t := by
  rw [charge, adjacent_integral G e f hne hall hshare hq P σ hs _ (fun g => simple_mem (F g)) t]
  refine norm_integral_le_of_norm_le
    (test_int hq (G.left e) (G.right e) (G.right f) (F e) (F f) σ P hs t) ?_
  filter_upwards with x
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_left (by positivity)
    (digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t (G.left e)) x)

theorem terminal (G : Graph V E) (e f : E) (hshare : G.left e = G.left f)
    (hq : 2 ≤ q) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (N : ℕ) (S : E → Set Plane) (hS : ∀ g, MeasurableSet (S g))
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ g z, ‖F g z‖ ≤ 1) (hz : ∀ g z, z ∉ S g → F g z = 0)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    level w N [] (fun t => ∫ x, ψ c (G.right e) (G.right f) (F e) (F f) t x
      ∂μ (G.left e) t) ≤
    (scalarCost q * Real.log (4/c)) * square.real (S e) + (2*c) * square.real (S f) := by
  let A := scalarCost q * Real.log (4/c)
  have he := density_level G hq w hw e (S e) (hS e) (F e) (hF e) (hz e) N
  have hf := density_level G hq w hw f (S f) (hS f) (F f) (hF f) (hz f) N
  rw [← hshare] at hf
  have hA : 0 ≤ A := mul_nonneg (by unfold scalarCost; positivity)
    (zero_le_one.trans (scalar_log hc hc1))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he hA)
    (mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*c by positivity)))
  rw [← level_mul, ← level_mul, ← level_add]
  refine level_mono hw.nonneg N [] fun t _ => ?_
  have h₁ := density_int hq (G.left e) (G.right e) (F e) (hF e) t t
  have h₂ := density_int hq (G.left e) (G.right f) (F f) (hF f) t t
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₁.const_mul A) (h₂.const_mul (2*c))]
  exact integral_mono (ψ_int hq hc hc1 _ _ _ _ _ (hF e) (hF f) t t)
    ((h₁.const_mul A).add (h₂.const_mul (2*c)))
    (ψ_upper hq hc hc1 _ _ _ _ (hF e) (hF f) t)

theorem weighted (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ g, g = e ∨ g = f) (hshare : G.left e = G.left f)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (N : ℕ) (S : E → Set Plane) (hS : ∀ g, MeasurableSet (S g))
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ g z, ‖F g z‖ ≤ 1) (hz : ∀ g z, z ∉ S g → F g z = 0)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∑ n ∈ Finset.range N, level w n [] (charge G σ (fun g => F g))) ≤
      (scalarCost q * Real.log (4/c)) * square.real (S e) + (2*c) * square.real (S f) := by
  obtain ⟨he,hf⟩ := selected_leaves G e f hall hshare P hP
  have hij : Joined G (G.left e) (G.right e) := ⟨e, rfl⟩
  have hik : Joined G (G.left e) (G.right f) := ⟨f, by rw [hshare]⟩
  refine le_trans ?_ (terminal G e f hshare hq w hw N S hS F hF hz c hc hc1)
  refine le_trans ?_ (integral_telescope hq w hw.nonneg (G.left e) _ _
    (test_int hq _ (G.right e) (G.right f) (F e) (F f) σ P hs)
    (ψ_int hq hc hc1 _ _ _ _ _ (hF e) (hF f))
    (ψ_nonneg hq hc _ _ _ _)
    (conditional_step G hq w hw _ _ _ hij hik _ _ (hF e) (hF f) σ P hs he hf hc) N)
  exact Finset.sum_le_sum fun n _ => level_mono hw.nonneg n [] fun t _ =>
    box_le G e f hne hall hshare hq P σ hs F t

end PathDigits

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- The support-area estimate with one logarithm and no dependence on depth. -/
theorem adjacent_restricted [Nonempty E] (G : Graph V E) (hq : 2 ≤ q) (e f : E) (hne : e ≠ f)
    (hall : ∀ g, g = e ∨ g = f) (hshare : G.left e = G.left f) :
    RestrictedDyadic G q (scalarCost q + 2) 1 := by
  intro P hP w hw σ hs N S hS hs0 hsfin F hF hz
  let n (g : E) := square.real (S g)
  have hn (g : E) : 0 < n g := ENNReal.toReal_pos (hs0 g) (hsfin g)
  rcases le_total (n e) (n f) with h | h
  · exact scalar_restrict n hn e f hall h
      (PathDigits.weighted G e f hne hall hshare hq P hP w hw σ hs N S hS F hF hz)
  · have hall' (g : E) := (hall g).symm
    exact scalar_restrict n hn f e hall' h
      (PathDigits.weighted G f e hne.symm hall' hshare.symm hq P hP w hw σ hs N S hS F hF hz)

/-- Theorem 1 for the two-edge path, with both edges ordered from the
shared vertex to the leaves. Both original exponents are arbitrary. -/
theorem adjacent_all (G : Graph V E) (q : ℕ) (p : E → ℝ) (e f : E) (hne : e ≠ f)
    (hall : ∀ g, g = e ∨ g = f) (hshare : G.left e = G.left f) :
    TheoremOne G q p := by
  have : Nonempty E := ⟨e⟩
  intro hq
  exact dyadic_reduction G q p (scalarCost q + 2) 1 (by unfold scalarCost; positivity)
    zero_lt_one (adjacent_restricted G hq e f hne hall hshare) hq

end Entangled
