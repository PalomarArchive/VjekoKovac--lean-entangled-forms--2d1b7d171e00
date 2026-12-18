module

public import Entangled.ContinuousGrid
public import Entangled.GreenOps

/-!
# Cell coefficients for the continuous form

For fixed center and positive scale the local integral against a grid
input is a finite sum. Index zero collects the whole complement of the
one-dimensional grid. Its presence preserves the cancellation in each
selected coordinate. The extra rows and columns of every input are zero.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type}

/-- Zero is the outside symbol and the interior symbols are shifted by one. -/
def symbol (n m : ℕ) (x : ℝ) : Fin (m+2) :=
  if x ∈ Ico (-(n:ℝ)) n then (Grid.tag m ((x+n)/(((2:ℕ):ℝ)*n))).succ else 0

def pad (m : ℕ) (U : Fin (m+1) × Fin (m+1) → ℂ) (i j : Fin (m+2)) : ℂ :=
  Fin.cases 0 (fun a => Fin.cases 0 (fun b => U (a,b)) j) i

theorem pad_symbol (n m : ℕ) (U : Fin (m+1) × Fin (m+1) → ℂ) (x y : ℝ) :
    pad m U (symbol n m x) (symbol n m y) =
      (box n).indicator (U ∘ project n m) (x,y) := by
  by_cases hx : x ∈ Ico (-(n:ℝ)) n <;> by_cases hy : y ∈ Ico (-(n:ℝ)) n <;>
    simp [pad, symbol, box, project, Grid.project, hx, hy]

theorem symbol_measurable (n m : ℕ) : Measurable (symbol n m) :=
  Measurable.ite measurableSet_Ico
    ((measurable_of_finite Fin.succ).comp ((Grid.tag_measurable m).comp
      (show Measurable (fun x : ℝ => (x+n)/(2*n)) by fun_prop))) measurable_const

def code (n m : ℕ) (L : Forms V) (z : Plane) (T : ℝ) (v : V → ℝ) (i : V) : Fin (m+2) :=
  symbol n m (L i z + T * v i)

theorem code_measurable (n m : ℕ) (L : Forms V) (z : Plane) (T : ℝ) :
    Measurable (code n m L z T) :=
  Measurable.of_eval fun i => (symbol_measurable n m).comp
    (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Integrate the given kernel over a single fibre of the label map. -/
def kernelMass (n m : ℕ) (L : Forms V) (φ : Family V) (z : Plane) (T : ℝ)
    (a : V → Fin (m+2)) : ℂ :=
  ∫ v in code n m L z T ⁻¹' {a}, φ z T v

def table (n m : ℕ) (G : Graph V E) (L : Forms V) (φ : Family V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (z : Plane) (T : ℝ) : ℂ :=
  ∑ a : V → Fin (m+2), (∏ e, pad m (U e) (a (G.left e)) (a (G.right e))) *
    kernelMass n m L φ z T a

omit [DecidableEq V] in
private theorem code_good (n m : ℕ) (L : Forms V) (z : Plane) (T : ℝ)
    (u : (V → Fin (m+2)) → ℂ) :
    Green.Good (fun v => u (code n m L z T v)) := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun b => ‖u b‖)).bddAbove
  exact ⟨(measurable_of_finite u).comp (code_measurable n m L z T),
    M, fun v => hM ⟨_,rfl⟩⟩

omit [DecidableEq V] in
private theorem combine (n m : ℕ) (L : Forms V) (φ : Family V) (z : Plane) (T : ℝ)
    {I : Type} [Fintype I] (w : I → ℂ) (a : I → V → Fin (m+2)) :
    (∑ i, w i * kernelMass n m L φ z T (a i)) =
      ∫ v, (∑ i, if code n m L z T v = a i then w i else 0) * φ z T v := by
  let f (i : I) (b : V → Fin (m+2)) := if b = a i then w i else 0
  have he (i : I) : w i * kernelMass n m L φ z T (a i) =
      ∫ v, f i (code n m L z T v) * φ z T v := by
    rw [kernelMass, ← integral_const_mul,
      ← integral_indicator ((code_measurable _ _ _ _ _) (measurableSet_singleton _))]
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : code n m L z T v = a i <;> simp [f, h]
  simp_rw [he, Finset.sum_mul]
  exact (integral_finsetSum _ (fun i _ =>
    (code_good n m L z T (f i)).integrable (φ z T))).symm

/-- No smoothness or boundedness assumptions on the finite input tables
are needed for the identity. -/
theorem table_eq (n m : ℕ) (G : Graph V E) (L : Forms V) (φ : Family V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (z : Plane) {T : ℝ} (hT : 0 < T) :
    absIntegral volume (localForm G L φ (values n m U) z T) = ‖table n m G L φ U z T‖ₑ := by
  let w (a : V → Fin (m+2)) := ∏ e, pad m (U e) (a (G.left e)) (a (G.right e))
  have he (v : V → ℝ) : graphProduct G (values n m U) (coord L T z v) =
      w (code n m L z T v) :=
    Finset.prod_congr rfl fun e _ => (pad_symbol n m (U e)
      (L (G.left e) z + T * v (G.left e)) (L (G.right e) z + T * v (G.right e))).symm
  have ht : table n m G L φ U z T = ∫ v, w (code n m L z T v) * φ z T v := by
    simpa only [table, w, id_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
      combine n m L φ z T w id
  rw [local_change _ _ _ _ _ hT, ht]
  simp_rw [he]
  exact ite_eq_left ((code_good n m L z T w).integrable (φ z T))

/-- For every assignment on the other coordinates, the full sum along
one selected coordinate is zero. This uses precisely the fibrewise
cancellation of the paper, without a factorization hypothesis. -/
theorem kernelMass_cancel (n m : ℕ) (L : Forms V) (φ : Family V)
    {P : Set V} (hφ : Admissible P φ) (z : Plane) {T : ℝ} (hT : 0 < T)
    (i : V) (hi : i ∈ P) (a : V → Fin (m+2)) :
    ∑ k, kernelMass n m L φ z T (Function.update a i k) = 0 := by
  let u (b : V → Fin (m+2)) : ℂ :=
    ∑ k, if b = Function.update a i k then 1 else 0
  have hu (b : V → Fin (m+2)) :
      u b = if ∀ j, j ≠ i → b j = a j then 1 else 0 := by
    unfold u
    rw [Finset.sum_eq_single_of_mem (b i) (Finset.mem_univ _)]
    · have he : b = Function.update a i (b i) ↔ ∀ j, j ≠ i → b j = a j := by
        constructor
        · intro h j hj
          simpa [Function.update_of_ne hj] using congrFun h j
        · intro h
          funext j
          by_cases hj : j = i
          · subst j; simp
          · rw [Function.update_of_ne hj, h j hj]
      simp only [he]
    intro k _ hne
    have hn : b ≠ Function.update a i k :=
      fun h => hne (by simpa using (congrFun h i).symm)
    simp [hn]
  have hf : Green.Free i (fun v => u (code n m L z T v)) := by
    intro v t
    dsimp only
    rw [hu, hu]
    have he : (∀ j, j ≠ i → code n m L z T (v + t • Green.dir i) j = a j) ↔
        (∀ j, j ≠ i → code n m L z T v j = a j) := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      simp [code, Green.dir, Pi.single_eq_of_ne hj]
    simp only [he]
  have hz := Green.cancel (code_good n m L z T u) hf (φ z T) (hφ.cancel z T hT i hi)
  have hc := combine n m L φ z T (fun _ => 1) (Function.update a i)
  simpa only [one_mul] using hc.trans hz

/-- Uniform in the grid, the total variation of the coefficients is at
most the L¹ norm of the kernel. -/
theorem kernelMass_norm (n m : ℕ) (L : Forms V) (φ : Family V) (z : Plane) (T : ℝ) :
    (∑ a, ‖kernelMass n m L φ z T a‖) ≤ ∫ v, ‖φ z T v‖ := by
  let s (a : V → Fin (m+2)) := code n m L z T ⁻¹' {a}
  have hm (a) : MeasurableSet (s a) :=
    code_measurable n m L z T (measurableSet_singleton a)
  let f (a) := (s a).indicator (fun v => ‖φ z T v‖)
  have hi (a) : Integrable (f a) := (φ z T).integrable.norm.indicator (hm a)
  calc
    _ ≤ ∑ a, ∫ v, f a v := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [show f a = (s a).indicator (fun v => ‖φ z T v‖) from rfl, integral_indicator (hm a)]
      exact norm_integral_le_integral_norm _
    _ = _ := by
      rw [← integral_finsetSum _ (fun a _ => hi a)]
      apply integral_congr_ae
      filter_upwards with v
      simp [f, s, Set.indicator]

/-- Exact cost for a finite input array. The center and scale are still
integrated, and the innermost graph integral is replaced by a finite sum. -/
theorem table_cost (n m : ℕ) (G : Graph V E) (L : Forms V) (φ : Family V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    continuousCost G L φ (values n m U) (Ioc a b) =
      ∫⁻ T in Ioc a b, (∫⁻ z, ‖table n m G L φ U z T‖ₑ) * ENNReal.ofReal T⁻¹ := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  exact congrArg (· * ENNReal.ofReal T⁻¹)
    (lintegral_congr fun z => table_eq n m G L φ U z (ha.trans hT.1))

end Entangled.ContinuousGrid
