module

public import Entangled.MoveAxis

/-!
# Entrywise weight differentiation for a star

Products retain their common row exactly once. Concatenation allows
different factors on the shared row, since only one block can contain
the normalized distinguished edge. Transposition puts a row insertion
in the column position of the logarithmic estimates.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Finset Matrix

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {B C H e : ℝ}

/-- The varying part of a matrix entry that depends on a single label. -/
structure Factor (a : Axis I B e) where
  val : ℝ → I → ℝ
  dot : I → ℝ
  diff : ∀ i, HasDerivAt (fun t => val t i) (dot i) 0
  base : ∀ i, |val 0 i| ≤ a.r i
  speed : ∀ i, |dot i| ≤ a.u i * a.r i

namespace Factor

variable {E : Type} [Fintype E] [DecidableEq E] {A : E → Axis D B e}

def pack (F : ∀ i, Factor (A i)) (hB : 0 ≤ B) (he : 0 ≤ e) :
    Factor (Axis.pack A hB he) where
  val t x := ∏ i, (F i).val t (x i)
  dot x := ∑ i, (∏ j ∈ univ.erase i, (F j).val 0 (x j)) * (F i).dot (x i)
  diff x := HasDerivAt.fun_finsetProd
    (f := fun i t => (F i).val t (x i)) (fun i _ => (F i).diff (x i))
  base x := by
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (F i).base _
  speed x := by
    change |∑ i, _| ≤ (∑ i, (A i).u (x i)) * ∏ i, (A i).r (x i)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_prod]
    have h := prod_le_prod₀ (s := univ.erase i) (fun _ _ => abs_nonneg _)
      (fun j _ => (F j).base (x j))
    refine (mul_le_mul h ((F i).speed _) (abs_nonneg _)
      (prod_nonneg fun j _ => (A j).hr _)).trans_eq ?_
    rw [← prod_erase_mul _ _ hi]
    ring

def off {a : Axis I B e} (X : Factor a) : Factor a.off :=
  ⟨X.val, X.dot, X.diff, X.base, X.speed⟩

end Factor

structure Block (a : Axis I B e) (b : Axis J C e) where
  val : ℝ → Matrix I J ℝ
  dot : Matrix I J ℝ
  diff : ∀ i j, HasDerivAt (fun t => val t i j) (dot i j) 0
  base : ∀ i j, |val 0 i j| ≤ a.r i * b.r j
  speed : ∀ i j, |dot i j| ≤ (a.u i + b.u j) * (a.r i * b.r j)

namespace Block

variable {a : Axis I B e} {b : Axis J C e} {c : Axis K H e}

/-- Any static bounded kernel times the two changing factors. -/
def ofFactors (X : Factor a) (Y : Factor b) (F : I → J → ℝ) (hf : ∀ i j, |F i j| ≤ 1) :
    Block a b where
  val t := Matrix.of fun i j => X.val t i * Y.val t j * F i j
  dot := Matrix.of fun i j => (X.dot i * Y.val 0 j + X.val 0 i * Y.dot j) * F i j
  diff i j := ((X.diff i).mul (Y.diff j)).mul_const (F i j)
  base i j := by
    rw [Matrix.of_apply, abs_mul, abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (hf i j)).trans ?_
    exact mul_le_mul (X.base _) (Y.base _) (abs_nonneg _) (a.hr _)
  speed i j := by
    rw [Matrix.of_apply, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hf i j)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (X.speed i) (Y.base j) (abs_nonneg _)
      (mul_nonneg (a.hu _) (a.hr _))) (mul_le_mul (X.base i) (Y.speed j)
        (abs_nonneg _) (a.hr _))).trans_eq ?_
    ring

def flip (F : Block a b) : Block b a where
  val t := (F.val t)ᵀ
  dot := F.dotᵀ
  diff i j := F.diff j i
  base i j := by rw [transpose_apply, mul_comm]; exact F.base _ _
  speed i j := by rw [transpose_apply, add_comm, mul_comm (b.r i)]; exact F.speed _ _

def join (F : Block a b) (G : Block a c) : Block a (b.join c) where
  val t := Matrix.fromCols (F.val t) (G.val t)
  dot := Matrix.fromCols F.dot G.dot
  diff := by rintro i (j|k); exact F.diff i j; exact G.diff i k
  base := by rintro i (j|k); exact F.base i j; exact G.base i k
  speed := by rintro i (j|k); exact F.speed i j; exact G.speed i k

theorem control (F : Block a b) {R : ℝ} (hR : 1 ≤ R) (ha : B ≤ R) (hb : C ≤ R) :
    Spectral.LogControl (F.val 0) F.dot a.r b.r a.u b.u b.z R (R * e) := by
  have hr := zero_le_one.trans hR
  exact ⟨a.hr,b.hr,a.hu,b.hu,hr,mul_nonneg hr a.he,F.base,F.speed,
    a.mass.trans ha, b.mass.trans hb, b.second.trans hb,
    a.travel.trans (mul_le_mul_of_nonneg_right ha a.he),
    b.travel.trans (mul_le_mul_of_nonneg_right hb b.he),
    b.joint.trans (mul_le_mul_of_nonneg_right hb b.he)⟩

end Block
end Entangled.Motion
