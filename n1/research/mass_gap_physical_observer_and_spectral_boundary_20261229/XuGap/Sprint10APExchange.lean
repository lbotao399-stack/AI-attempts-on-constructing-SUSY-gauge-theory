import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two oppositely moving doublets at the charged twist (0,0,0,π).
The true all-AP vacuum is positive, differentiable and even in t.
No massless inverse on a singular field is used.
-/

noncomputable section
namespace XuGap.Sprint10
open Real

def axisHeightSq (n : ℝ) (t : ℝ) := (1 - Real.cos ((π + t) / n)) / 2

theorem axis_slope (n : ℝ) :
    HasDerivAt (axisHeightSq n) (Real.sin (π/n) / (2*n)) 0 := by
  have hd := (((((hasDerivAt_id' (0 : ℝ)).const_add π).div_const n).cos).const_sub
    (1 : ℝ)).div_const 2
  unfold axisHeightSq
  convert hd using 1
  rw [add_zero]
  ring

theorem axis_split (n t : ℝ) (hn : 2 ≤ n) (ht : 0 < t) (ht' : t < π) :
    axisHeightSq n (-t) < axisHeightSq n 0 ∧ axisHeightSq n 0 < axisHeightSq n t := by
  have h : 0 < n := by linarith
  have h₁ : 0 < (π + -t) / n := div_pos (by linarith) h
  have h₂ : (π + -t) / n < π / n := (div_lt_div_iff_of_pos_right h).mpr (by linarith)
  have h₃ : π / n < (π + t) / n := (div_lt_div_iff_of_pos_right h).mpr (by linarith)
  have h₄ : (π+t) / n ≤ π := (div_le_iff₀ h).mpr (by nlinarith [pi_pos])
  have hc := cos_lt_cos_of_nonneg_of_le_pi h₁.le (h₃.le.trans h₄) h₂
  have hc' := cos_lt_cos_of_nonneg_of_le_pi (h₁.le.trans h₂.le) h₄ h₃
  unfold axisHeightSq
  rw [add_zero]
  constructor <;> linarith

theorem reflected_deriv (f : ℝ → ℝ) (d : ℝ) (h : HasDerivAt f d 0) :
    HasDerivAt (fun t => f (-t)) (-d) 0 := by
  have hd : HasDerivAt f d (0 - 0) := by simpa using h
  simpa using hd.comp_const_sub 0 0

theorem even_vacuum (P : ℝ → ℝ) (he : ∀ t, P (-t) = P t)
    (hd : DifferentiableAt ℝ P 0) : HasDerivAt P 0 0 := by
  have h := reflected_deriv P _ hd.hasDerivAt
  rw [show (fun t => P (-t)) = P from funext he] at h
  have hv : deriv P 0 = 0 := by linarith [h.unique hd.hasDerivAt]
  simpa only [hv] using hd.hasDerivAt

def doublet (n : ℝ) (P : ℝ → ℝ) (t : ℝ) :=
  2 * (P t / axisHeightSq n t - P t)

/-- The mask of the lower pair has a strictly positive first-order
change while the full smooth majorant is stationary to first order. -/
theorem ap_exchange (n : ℝ) (hn : 2 ≤ n) (P : ℝ → ℝ)
    (he : ∀ t, P (-t) = P t) (hd : DifferentiableAt ℝ P 0) (hp : 0 < P 0) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t => doublet n P (-t)) v 0 ∧
      HasDerivAt (fun t => doublet n P (-t) + doublet n P t) 0 0 := by
  have h : 0 < n := by linarith
  have h₁ : 0 < π / n := div_pos pi_pos h
  have h₂ : π / n < π := (div_lt_iff₀ h).mpr (by nlinarith [pi_pos])
  have hs := Real.sin_pos_of_pos_of_lt_pi h₁ h₂
  have ha : 0 < axisHeightSq n 0 := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h₂.le h₁
    rw [Real.cos_zero] at hc
    unfold axisHeightSq
    rw [add_zero]
    linarith
  have hv := even_vacuum P he hd
  have hw := (((hv.div (axis_slope n) ha.ne').sub hv).const_mul (2 : ℝ))
  let v := 2 * (P 0 * (Real.sin (π/n) / (2*n)) / (axisHeightSq n 0)^2)
  have hder : HasDerivAt (doublet n P) (-v) 0 := by
    unfold doublet v
    convert hw using 1
    ring
  have hlo := reflected_deriv _ _ hder
  rw [neg_neg] at hlo
  exact ⟨v, by unfold v; positivity, hlo, by simpa using hlo.add hder⟩

end XuGap.Sprint10
#print axioms XuGap.Sprint10.axis_slope
#print axioms XuGap.Sprint10.axis_split
#print axioms XuGap.Sprint10.reflected_deriv
#print axioms XuGap.Sprint10.even_vacuum
#print axioms XuGap.Sprint10.ap_exchange
