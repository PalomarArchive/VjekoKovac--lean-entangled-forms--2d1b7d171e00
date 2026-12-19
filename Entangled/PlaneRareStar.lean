module

public import Entangled.PlaneRareMixed
public import Entangled.PlaneRareRow
public import Entangled.PlaneRowEdge

/-!
# An actual Gaussian star with one distinguished column

The ordinary labels are the vertices in a finite neighbour set, which
may be empty. All directions are the scaled Gaussian centre derivatives
on the individual cells. A letter outside the star contributes zero.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Matrix Finset

structure RareStar (V D : Type) where
  r : V
  a : V
  s : Finset V
  ha : a ≠ r
  ar : a ∉ s
  rr : r ∉ s
  U : D → D → ℝ
  F : V → D → D → ℝ

namespace RareStar

variable {V D : Type} (A : RareStar V D)

theorem ordinary_ne_row {i : V} (hi : i ∈ A.s) : i ≠ A.r := fun h => A.rr (h ▸ hi)
theorem ordinary_ne_exceptional {i : V} (hi : i ∈ A.s) : i ≠ A.a := fun h => A.ar (h ▸ hi)

def S (X : V → D → ℝ) := Atom.matrixOf (X A.r) (X A.a) A.U
def C (X : V → D → ℝ) :=
  massBlock (X A.r) (fun j : A.s => X j) (fun j : A.s => A.F j)
def radius (X : V → D → ℝ) (x : D) := Real.sqrt (X A.r x)
def edges (X : V → D → ℝ) (j : V) := Atom.matrixOf (X A.r) (X j) (A.F j)

theorem C_eq {X : V → D → ℝ} (h : ∀ i j, 0 < X i j) :
    A.C X = block (A.radius X) (A.edges X) A.s :=
  massBlock_eq_block _ (h A.r) X A.F A.s

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {R : Reference V D} {t l b : ℝ} {p : V → ℝ}

def E (l : ℝ) (X : V → D → ℝ) := rarePotential l (A.S X) (A.C X)

def special (R : Reference V D) (t : ℝ) (p : V → ℝ) (i : V) (x : D) :=
  if A.a = i then R.Z t p A.a x else 0

def ordinary (R : Reference V D) (t : ℝ) (p : V → ℝ) :=
  R.columnZ t p (fun k : A.s => k.val)

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem special_zero {i : V} (hi : i ≠ A.a) : A.special R t p i = 0 := by
  funext x
  simp [special, Ne.symm hi]

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem special_self : A.special R t p A.a = R.Z t p A.a := by
  funext x
  simp [special]

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem ordinary_zero {i : V} (hi : i ∉ A.s) : A.ordinary R t p i = 0 := by
  funext y
  have hn (k : A.s) : k.val ≠ i := fun h => hi (h ▸ k.property)
  simp [ordinary, Reference.columnZ, hn]

omit [DecidableEq D] in
theorem trace_S (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x) :
    R.TraceBlock t p A.r A.S (A.special R t p) :=
  R.trace_edge ht hm A.ha A.U

omit [DecidableEq D] in
theorem trace_C (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x) :
    R.TraceBlock t p A.r A.C (A.ordinary R t p) :=
  R.traceBlock_massBlock ht hm (v := fun k : A.s => k.val)
    Subtype.val_injective (fun k => A.ordinary_ne_row k.property) _

variable (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x) (h : small l (A.S (R.mass t p)))
include ht hm h

theorem smooth : ContDiffAt ℝ 2 (A.E l) (R.mass t p) :=
  R.rare_smooth (A.trace_S ht hm) (A.trace_C ht hm) h

theorem symmetric (i j : V) : R.Q (A.E l) t p i j = R.Q (A.E l) t p j i := by
  have hd := A.smooth ht hm h
  exact R.Q_symmetric _ _
    ((hd.eventually (by norm_num)).mono fun _ he => he.differentiableAt (by norm_num))
    ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) i j

theorem Q_ordinary {i : V} (hi : i ≠ A.r) (ha : i ≠ A.a) :
    R.Q (A.E l) t p i i = 0 :=
  (R.A_Q_rare_ordinary (A.trace_S ht hm) (A.trace_C ht hm) h i hi (A.special_zero ha)).2

theorem Q_special :
    let M := R.mass t p
    R.Q (A.E l) t p A.a A.a = rarePure l (A.S M) (block (A.radius M) (A.edges M) A.s)
      (corr (A.S M) (R.Z t p A.a)) := by
  have hh := (R.A_Q_rare_exceptional (A.trace_S ht hm) (A.trace_C ht hm) h A.a A.ha
    (A.ordinary_zero A.ar)).2
  rw [A.special_self, A.C_eq hm] at hh
  exact hh

theorem Q_pair {i j : V} (hi : i ≠ A.r) (hj : j ≠ A.r) (hne : i ≠ j) (ha : i ≠ A.a) :
    let M := R.mass t p
    let W := A.ordinary R t p
    let U := corr (A.S M) (A.special R t p j)
    R.Q (A.E l) t p i j =
      hsDot (corr (A.C M) (W i * W j)) (resProduct l (A.S M)) +
      hsDot (corr (A.C M) (W i)) (res l (A.S M) * U * res l (A.S M)) :=
  R.Q_rare_mixed (A.trace_S ht hm) (A.trace_C ht hm)
    (R.joint_edge ht hm A.U) (R.joint_block ht hm (v := fun k : A.s => k.val)
      Subtype.val_injective _) h i j hi hj hne (A.special_zero ha)

theorem Q_ordinary_pair {i j : V} (hi : i ∈ A.s) (hj : j ∈ A.s) (hne : i ≠ j) :
    let M := R.mass t p
    R.Q (A.E l) t p i j =
      hsDot (word (A.radius M) (A.edges M) A.s (chooseDir (R.Z t p) {i,j}))
        (resProduct l (A.S M)) := by
  intro M
  rw [A.Q_pair ht hm h (A.ordinary_ne_row hi) (A.ordinary_ne_row hj) hne
    (A.ordinary_ne_exceptional hi), A.special_zero (A.ordinary_ne_exceptional hj)]
  simp only [ordinary, R.columnZ_pair t p A.s i j hi hj hne, A.C_eq hm, corr_block]
  simp [corr, hsDot, M]

theorem Q_special_pair {i : V} (hi : i ∈ A.s) :
    let M := R.mass t p
    let U := corr (A.S M) (R.Z t p A.a)
    R.Q (A.E l) t p A.a i =
      hsDot (word (A.radius M) (A.edges M) A.s (chooseDir (R.Z t p) {i}))
        (res l (A.S M) * U * res l (A.S M)) := by
  intro M U
  rw [A.symmetric ht hm h, A.Q_pair ht hm h (A.ordinary_ne_row hi) A.ha
    (A.ordinary_ne_exceptional hi) (A.ordinary_ne_exceptional hi),
    A.special_self, A.ordinary_zero A.ar, mul_zero]
  simp only [ordinary, R.columnZ_prod t p A.s i hi, A.C_eq hm, corr_block]
  simp [corr, hsDot, M, U]

theorem Q_missing {i j : V} (hi : i ≠ A.r) (hj : j ≠ A.r) (hne : i ≠ j)
    (ha : i ∉ insert A.a A.s) : R.Q (A.E l) t p i j = 0 := by
  rw [mem_insert, not_or] at ha
  rw [A.Q_pair ht hm h hi hj hne ha.1, A.ordinary_zero ha.2]
  simp [hsDot, corr]

theorem Q_support {i j : V} (hi : i ≠ A.r) (hj : j ≠ A.r) (hne : i ≠ j)
    (hn : R.Q (A.E l) t p i j ≠ 0) : i ∈ insert A.a A.s ∧ j ∈ insert A.a A.s := by
  constructor
  · exact by_contra fun h' => hn (A.Q_missing ht hm h hi hj hne h')
  · exact by_contra fun h' => hn ((A.symmetric ht hm h i j).trans
      (A.Q_missing ht hm h hj hi hne.symm h'))

omit h in
theorem Q_nonneg (hl : 0 < l) (hb : l*b ≤ 1/4) (hop : opSq (A.S (R.mass t p))ᵀ b)
    (i : V) : 0 ≤ R.Q (A.E l) t p i i := by
  have he := small_of_op hop hl.le hb
  by_cases hi : i = A.r
  · subst i
    exact (mul_nonneg zero_le_two (energy_nonneg _)).trans
      (R.Q_rare_row (A.trace_S ht hm) (A.trace_C ht hm) hl.le hb hop)
  by_cases ha : i = A.a
  · subst i
    rw [A.Q_special ht hm he]
    exact (mul_nonneg hl.le (energy_nonneg _)).trans
      (rare_pure hl hb hop _ (corr_symm _ _))
  rw [A.Q_ordinary ht hm he hi ha]

end RareStar
end Entangled.ContinuousGrid
