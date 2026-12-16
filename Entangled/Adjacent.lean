module

public import Entangled.Matching
public import Entangled.RowSum

@[expose] public section

/-!
# A path of length two at the Hilbert space exponents

In both inputs, the first coordinate is the common vertex. At a fixed value
of that coordinate the two leaf integrals factor. Their squared norms are
the two one-leaf energies from the dyadic row calculation. Cauchy–Schwarz
in the common coordinate and then on the tree give constant one.
-/
noncomputable section
namespace Entangled
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

omit [DecidableEq V] in
theorem triple_projection (hq : 2 ≤ q) (t : Path V q) (i j k : V)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (boxMeasure t).map (fun x => (x i, x j, x k)) =
      (cell (base t i) (width t)).prod ((cell (base t j) (width t)).prod
        (cell (base t k) (width t))) := by
  let μ : V → Measure ℝ := fun i => cell (base t i) (width t)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => cell_probability _ (width_pos t hq)
  have hi : iIndepFun (fun (i : V) (x : V → ℝ) => x i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hm (r : V) : Measurable (fun x : V → ℝ => x r) := measurable_pi_apply _
  have hp := hi.indepFun_prodMk hm j k i hij.symm hik.symm
  have he := hp.symm.map_prod_eq_prod_map_map (hm i).aemeasurable
    ((hm j).prodMk (hm k)).aemeasurable
  have he' := (hi.indepFun hjk).map_prod_eq_prod_map_map (hm j).aemeasurable (hm k).aemeasurable
  have hm' (r : V) : (Measure.pi μ).map (fun x => x r) = μ r := (measurePreserving_eval μ r).map_eq
  rw [he', hm', hm', hm'] at he
  exact he

theorem row_CS (μ : Measure ℝ) (u v s : ℝ → ℂ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hs : ∀ x, ‖s x‖ ≤ 1) :
    ‖∫ x, s x * (u x * v x) ∂μ‖^2 ≤
      (∫ x, ‖u x‖^2 ∂μ) * ∫ x, ‖v x‖^2 ∂μ := by
  have h₁ : ‖∫ x, s x * (u x * v x) ∂μ‖ ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    refine norm_integral_le_of_norm_le (hu.norm.integrable_mul hv.norm) ?_
    filter_upwards with x
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (hs x)
  have h₂ := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => ‖u x‖) (g := fun x => ‖v x‖)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using hu.norm) (by simpa using hv.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h₂
  refine (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- Integrating out the two leaves, including their multipliers. -/
theorem adjacent_integral (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f) (hshare : G.left e = G.left f)
    (hq : 2 ≤ q) (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) (t : Path V q) :
    (∫ x, graphProduct G F x * mask σ t x ∂boxMeasure t) =
      ∫ x, digitFn (base t (G.left e)) (width t) (σ t (G.left e)) x *
        ((∫ y, F e (x,y) * digitFn (base t (G.right e)) (width t) (σ t (G.right e)) y
          ∂cell (base t (G.right e)) (width t)) *
        (∫ z, F f (x,z) * digitFn (base t (G.right f)) (width t) (σ t (G.right f)) z
          ∂cell (base t (G.right f)) (width t)))
      ∂cell (base t (G.left e)) (width t) := by
  classical
  let i := G.left e
  let j := G.right e
  let k := G.right f
  have hij : i ≠ j := G.distinct e
  have hik : i ≠ k := by simpa [i, k, hshare] using G.distinct f
  have hjk : j ≠ k := by
    intro he
    apply hne
    apply G.simple
    change ({G.left e, j} : Set V) = {G.left f, k}
    rw [hshare, he]
  have hset : Finset.univ = ({e,f} : Finset E) := by
    ext a
    simp [hall a]
  have hver : Finset.univ = ({i,j,k} : Finset V) := by
    ext a
    obtain ⟨g, hg⟩ := G.incident a
    rcases hall g with rfl | rfl
    · simp [i,j]
      tauto
    · simp [i,k,hshare]
      tauto
  let μ (a : V) := cell (base t a) (width t)
  have hμ (a : V) : IsProbabilityMeasure (μ a) := cell_probability _ (width_pos t hq)
  let π := fun x : V → ℝ => (x i, x j, x k)
  have hm : Measurable π := (measurable_pi_apply i).prodMk
    ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hπ : (boxMeasure t).map π = (μ i).prod ((μ j).prod (μ k)) :=
    triple_projection hq t i j k hij hik hjk
  let S (a : V) := digitFn (base t a) (width t) (σ t a)
  have hS (a : V) : Measurable (S a) := measurable_digitFn _ _ _
  have hb (a : V) (x : ℝ) : ‖S a x‖ ≤ 1 :=
    digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t a) _
  let M := (boxMeasure t).map π
  let K (z : ℝ × ℝ × ℝ) :=
    S i z.1 * ((F e (z.1,z.2.1) * S j z.2.1) * (F f (z.1,z.2.2) * S k z.2.2))
  have hident (x : V → ℝ) : graphProduct G F x * mask σ t x = K (π x) := by
    rw [graphProduct, hset, Finset.prod_pair hne, mask, hver, Finset.prod_insert
      (by simp [hij,hik]), Finset.prod_pair hjk]
    dsimp [K, π, S, edge, i, j, k]
    rw [hshare]
    ring
  have hf₁ : MemLp (fun z : ℝ × ℝ × ℝ => F e (z.1,z.2.1)) 2 M := by
    have hu : Measurable (fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)) := by fun_prop
    refine MemLp.comp_of_map (g := F e) ?_ hu.aemeasurable
    unfold M
    rw [Measure.map_map hu hm]
    exact box_edge_memLp G hq e (hF e) t
  have hf₂ : MemLp (fun z : ℝ × ℝ × ℝ => F f (z.1,z.2.2)) 2 M := by
    have hu : Measurable (fun z : ℝ × ℝ × ℝ => (z.1,z.2.2)) := by fun_prop
    refine MemLp.comp_of_map (g := F f) ?_ hu.aemeasurable
    unfold M
    rw [Measure.map_map hu hm]
    change MemLp (F f) 2 ((boxMeasure t).map (fun x => (x (G.left e), x (G.right f))))
    rw [hshare]
    exact box_edge_memLp G hq f (hF f) t
  have hK : Integrable K M := by
    let sign := fun z : ℝ × ℝ × ℝ => S i z.1 * (S j z.2.1 * S k z.2.2)
    have hsign : Measurable sign := (hS i |>.comp measurable_fst).mul
      (((hS j).comp measurable_snd.fst).mul ((hS k).comp measurable_snd.snd))
    have hb' (z : ℝ × ℝ × ℝ) : ‖sign z‖ ≤ 1 := by
      unfold sign
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_left (by positivity) (hb i _)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hb j _)).trans (hb k _))
    apply ((hf₁.integrable_mul hf₂).bdd_mul hsign.aestronglyMeasurable
      (Filter.Eventually.of_forall hb')).congr
    filter_upwards with z
    dsimp [sign, K]
    ring
  simp_rw [hident]
  rw [← integral_map hm.aemeasurable hK.aestronglyMeasurable, hπ, integral_prod K
    (by rw [← hπ]; exact hK)]
  apply integral_congr_ae
  filter_upwards with x
  exact (integral_const_mul _ _).trans (congrArg (S i x * ·)
    (integral_prod_mul (μ := μ j) (ν := μ k)
      (fun y => F e (x,y) * S j y) (fun z => F f (x,z) * S k z)))

theorem adjacent_local (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f) (hshare : G.left e = G.left f)
    (hq : 2 ≤ q) (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) (t : Path V q) :
    charge G σ F t ^ 2 ≤ rowEnergy (G.left e) (G.right e) (F e) σ t *
      rowEnergy (G.left f) (G.right f) (F f) σ t := by
  rw [charge, adjacent_integral G e f hne hall hshare hq P σ hs F hF t, ← hshare]
  exact row_CS _ _ _ _
    (row_memLp hq (G.left e) (G.right e) (F e) (hF e) σ P hs t)
    (row_memLp hq (G.left e) (G.right f) (F f) (hF f) σ P hs t)
    (digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t (G.left e)))

omit [Fintype V] [DecidableEq V] in
theorem selected_leaves (G : Graph V E) (e f : E)
    (hall : ∀ i, i = e ∨ i = f) (hshare : G.left e = G.left f)
    (P : Set V) (hP : Selected G P) : G.right e ∈ P ∧ G.right f ∈ P := by
  obtain ⟨a, ha, hna⟩ := Set.not_subset.mp (hP f)
  obtain ⟨b, hb, hnb⟩ := Set.not_subset.mp (hP e)
  obtain ⟨g, hg⟩ := G.incident a
  obtain ⟨u, hu⟩ := G.incident b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hna hnb
  constructor
  · rcases hall g with rfl | rfl
    · rcases hg with h | h
      · exact False.elim (hna.1 (h.trans hshare))
      · exact h ▸ ha
    · exact False.elim (hg.elim hna.1 hna.2)
  · rcases hall u with rfl | rfl
    · exact False.elim (hu.elim hnb.1 hnb.2)
    · rcases hu with h | h
      · exact False.elim (hnb.1 (h.trans hshare.symm))
      · exact h ▸ hb

theorem adjacent_bound (G : Graph V E) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f) (hshare : G.left e = G.left f)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) :
    dyadic G w σ F ≤ eLpNorm (F e) 2 square * eLpNorm (F f) 2 square := by
  classical
  have hset : Finset.univ = ({e,f} : Finset E) := by
    ext a
    simp [hall a]
  have hp : Holder (fun _ : E => (2 : ℝ)) := by
    constructor
    · intro; norm_num
    · rw [hset, Finset.sum_pair hne]; norm_num
  have hin : Inputs (fun _ => 2) F square := fun i => by simpa using hF i
  obtain ⟨he,hf⟩ := selected_leaves G e f hall hshare P hP
  have hn (i : E) (t : Path V q) : 0 ≤ rowEnergy (G.left i) (G.right i) (F i) σ t :=
    integral_nonneg (fun _ => sq_nonneg _)
  have row_sum (g : E) (hg : G.right g ∈ P) :=
    row_energy_sum G hq w hw (G.left g) (G.right g) ⟨g, rfl⟩ (F g) (hF g) σ P hs hg
  exact sum_from_energy G hq hp w hw hs F hin _ _ (hn e) (hn f)
    (adjacent_local G e f hne hall hshare hq P σ hs F hF)
    _ _ (hF e).ne (hF f).ne (row_sum e he) (row_sum f hf)

theorem adjacent (G : Graph V E) (q : ℕ) (e f : E) (hne : e ≠ f)
    (hall : ∀ i, i = e ∨ i = f) (hshare : G.left e = G.left f) :
    TheoremOne G q (fun _ => 2) := by
  classical
  intro hq _
  refine ⟨1, zero_le_one, ?_⟩
  intro P hP w hw σ hs F hF
  have hset : Finset.univ = ({e,f} : Finset E) := by
    ext a
    simp [hall a]
  rw [normProduct, hset, Finset.prod_pair hne, ENNReal.ofReal_one, one_mul]
  have hF' : ∀ i, MemLp (F i) 2 square := fun i => by simpa using hF i
  simpa using adjacent_bound G e f hne hall hshare hq P hP w hw σ hs F hF'

end Entangled
