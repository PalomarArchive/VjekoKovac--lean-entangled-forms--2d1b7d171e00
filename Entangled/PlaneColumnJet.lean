module

public import Entangled.PlaneColumnTrace
public import Entangled.PlaneRegularCompact

/-!
# Uniform local bounds for two successive measure derivatives

The derivatives are taken on a plane passing through the given positive
mass array. A product rule gives bounds involving exactly the same
enlarged masses as for the undifferentiated square roots.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open Spectral Matrix Filter Finset
open scoped Matrix.Norms.Elementwise Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Jet (F : ℝ → ℝ → X) (B : ℝ) : Prop :=
  ∃ (d : X) (D : ℝ → X) (e : X), HasDerivAt (fun s => F s 0) d 0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (F s) (D s) 0) ∧ HasDerivAt D e 0 ∧
    ‖F 0 0‖ ≤ B ∧ ‖d‖ ≤ B ∧ ‖D 0‖ ≤ B ∧ ‖e‖ ≤ B

namespace Jet
variable {F G : ℝ → ℝ → ℝ} {a b : ℝ}

theorem mono {H : ℝ → ℝ → X} (h : Jet H a) (hab : a ≤ b) : Jet H b := by
  obtain ⟨d,D,e,hd,hD,he,h₀,h₁,h₂,h₃⟩ := h
  exact ⟨d,D,e,hd,hD,he,h₀.trans hab,h₁.trans hab,h₂.trans hab,h₃.trans hab⟩

theorem const (a : ℝ) : Jet (fun _ _ => a) |a| := by
  exact ⟨0,fun _ => 0,0,hasDerivAt_const _ _,
    Eventually.of_forall fun _ => hasDerivAt_const _ _, hasDerivAt_const _ _,
    (Real.norm_eq_abs _).le,by simp,by simp,by simp⟩

theorem mul (hF : Jet F a) (hG : Jet G b) :
    Jet (fun s u => F s u * G s u) (4*a*b) := by
  obtain ⟨d,D,e,hd,hD,he,h₀,h₁,h₂,h₃⟩ := hF
  obtain ⟨f,K,k,hf,hK,hk,h₄,h₅,h₆,h₇⟩ := hG
  have ha := (norm_nonneg _).trans h₀
  have hb := (norm_nonneg _).trans h₄
  have mul_le {x y : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ha)
  have both {x y u v : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hu : ‖u‖ ≤ a)
      (hv : ‖v‖ ≤ b) : ‖x*y + u*v‖ ≤ a*b+a*b :=
    (norm_add_le _ _).trans (add_le_add (mul_le hx hy) (mul_le hu hv))
  refine ⟨_, fun s => D s * G s 0 + F s 0 * K s, _, hd.fun_mul hf,
    (hD.and hK).mono fun _ h => h.1.fun_mul h.2, (he.fun_mul hf).fun_add (hd.fun_mul hk), ?_⟩
  have hn := mul_nonneg ha hb
  refine ⟨(mul_le h₀ h₄).trans (by linarith), (both h₁ h₄ h₀ h₅).trans (by linarith),
    (both h₂ h₄ h₀ h₆).trans (by linarith), ?_⟩
  exact (norm_add_le _ _).trans ((add_le_add (both h₃ h₄ h₂ h₅)
    (both h₁ h₆ h₀ h₇)).trans_eq (by ring))

theorem prod {I : Type} (s : Finset I) (f : I → ℝ → ℝ → ℝ) (B : I → ℝ)
    (h : ∀ i, Jet (f i) (B i)) :
    Jet (fun x y => ∏ i ∈ s, f i x y) (4^s.card * ∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ]
    exact ((h i).mul ih).mono (by exact le_of_eq (by ring))

theorem root {x y z a : ℝ} (hx : 0 < x)
    (h₀ : Real.sqrt x ≤ a) (h₁ : |y / (2 * Real.sqrt x)| ≤ a)
    (h₂ : |z / (2 * Real.sqrt x)| ≤ a)
    (h₃ : |y*z / (4 * Real.sqrt x ^ 3)| ≤ a) :
    Jet (fun s u => Real.sqrt (x + s*y + u*z)) a := by
  have hs : HasDerivAt (fun s : ℝ => x + s*y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), 0 < x + s*y :=
    continuousAt_const.eventually_lt hs.continuousAt (by simpa using hx)
  have hh : HasDerivAt (fun s : ℝ => Real.sqrt (x + s*y)) (y/(2 * Real.sqrt x)) 0 := by
    simpa using hs.sqrt (by simpa using hx.ne')
  have hu : HasDerivAt (fun s => z / (2 * Real.sqrt (x + s*y)))
      (-(y*z / (4 * Real.sqrt x ^ 3))) 0 := by
    have hr := Real.sqrt_pos.mpr hx
    refine ((hasDerivAt_const (0:ℝ) z).div (hh.const_mul 2)
      (by simp; positivity)).congr_deriv ?_
    simp only [zero_mul, add_zero]
    field_simp
    ring
  refine ⟨y/(2 * Real.sqrt x),_,_,?_,?_,hu,?_,?_,?_,?_⟩
  · simpa using hh
  · filter_upwards [hp] with s h
    have h' : HasDerivAt (fun u : ℝ => x+s*y + u*z) z 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const z).const_add (x+s*y)
    simpa using h'.sqrt (by simpa using h.ne')
  · simpa only [Real.norm_eq_abs,zero_mul,add_zero,abs_neg,abs_of_nonneg (Real.sqrt_nonneg x)] using h₀
  · simpa only [Real.norm_eq_abs,zero_mul,add_zero,abs_neg,abs_of_nonneg (Real.sqrt_nonneg x)] using h₁
  · simpa only [Real.norm_eq_abs,zero_mul,add_zero,abs_neg,abs_of_nonneg (Real.sqrt_nonneg x)] using h₂
  · simpa only [Real.norm_eq_abs,zero_mul,add_zero,abs_neg,abs_of_nonneg (Real.sqrt_nonneg x)] using h₃

variable {I J : Type} [Fintype I] [Fintype J]

theorem matrix {T : ℝ → ℝ → Matrix I J ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, Jet (fun s u => T s u i j) a) : Jet T a := by
  have of_entry {f : ℝ → Matrix I J ℝ} {D : Matrix I J ℝ}
      (hv : ∀ i j, HasDerivAt (fun t => f t i j) (D i j) 0) : HasDerivAt f D 0 := by
    let L : (I → J → ℝ) →L[ℝ] Matrix I J ℝ :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i =>
      hasDerivAt_pi.mpr fun j => hv i j)
  unfold Jet at h
  choose d D e hh using h
  refine ⟨Matrix.of d, fun s => Matrix.of (fun i j => D i j s), Matrix.of e,
    of_entry (fun i j => (hh i j).1), ?_, of_entry (fun i j => (hh i j).2.2.1),
    (Matrix.norm_le_iff ha).mpr fun i j => (hh i j).2.2.2.1,
    (Matrix.norm_le_iff ha).mpr fun i j => (hh i j).2.2.2.2.1,
    (Matrix.norm_le_iff ha).mpr fun i j => (hh i j).2.2.2.2.2.1,
    (Matrix.norm_le_iff ha).mpr fun i j => (hh i j).2.2.2.2.2.2⟩
  exact (eventually_all.mpr fun i => eventually_all.mpr fun j => (hh i j).2.1).mono
    fun _ hu => of_entry hu

end Jet
end Entangled.ContinuousGrid.Column
