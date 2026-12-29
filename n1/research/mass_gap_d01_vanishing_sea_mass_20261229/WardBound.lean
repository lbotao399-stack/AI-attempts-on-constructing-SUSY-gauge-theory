import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-!
All readings here have the barred normalizations of ward.md.
The two rows of the Ward system have a single common divisor.
-/

structure WardRead where
  c₁ : ℂ
  c₂ : ℂ
  s₁ : ℂ
  s₂ : ℂ
  t₁ : ℂ
  t₂ : ℂ

def WardRead.determinant (x : WardRead) := x.c₁*x.t₂-x.c₂*x.t₁
def WardRead.numerator (x : WardRead) := x.s₂*x.t₁-x.s₁*x.t₂

theorem eliminate_mixing (x : WardRead) (A m : ℂ)
    (h₁ : x.s₁ + A*x.t₁ + m*x.c₁ = 0)
    (h₂ : x.s₂ + A*x.t₂ + m*x.c₂ = 0) :
    x.numerator = m*x.determinant := by
  unfold WardRead.numerator WardRead.determinant
  linear_combination x.t₁ * h₂ - x.t₂ * h₁

theorem coefficient_margin (a : ℂ) (ha : ‖a‖ ≤ 1/4) :
    7/4 ≤ ‖(2:ℂ)-a‖ ∧ ‖((2:ℂ)-a)⁻¹-1/2‖ ≤ 1/14 := by
  have h : 7/4 ≤ ‖(2:ℂ)-a‖ := by
    have h' := norm_sub_norm_le (2:ℂ) a
    norm_num at h'
    linarith
  have hn : (2:ℂ)-a ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨h, ?_⟩
  have e : (((2:ℂ)-a)⁻¹-1/2) * (2-a) = a/2 := by
    rw [sub_mul, inv_mul_cancel₀ hn]
    ring
  have he := congrArg norm e
  rw [norm_mul, norm_div] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (((2:ℂ)-a)⁻¹-1/2))]

theorem both_weights (x y : ℂ) (hx : ‖x-1/2‖ ≤ 1/14) (hy : ‖y-1/2‖ ≤ 1/14) :
    6/7 ≤ ‖x+y‖ := by
  have e : x+y-1 = (x-1/2)+(y-1/2) := by ring
  have h := norm_add_le (x-1/2) (y-1/2)
  rw [← e] at h
  have hr := norm_sub_norm_le (1:ℂ) (x+y)
  rw [norm_one, norm_sub_rev] at hr
  linarith

def WardRead.approaches (x : WardRead) (c t : ℂ) (e M : ℝ) : Prop :=
  ‖x.c₁‖ ≤ e ∧ ‖x.s₂‖ ≤ e ∧ ‖x.t₂‖ ≤ e ∧ ‖x.c₂-c‖ ≤ e ∧ ‖x.t₁-t‖ ≤ e ∧
  ‖x.s₁‖ ≤ M ∧ ‖x.t₁‖ ≤ M ∧ ‖x.t₂‖ ≤ M ∧ ‖c‖ ≤ M

theorem ward_polynomials (x : WardRead) (c t : ℂ) {e M : ℝ}
    (h : x.approaches c t e M) :
    ‖x.determinant + c*t‖ ≤ 3*e*M ∧ ‖x.numerator‖ ≤ 2*e*M := by
  obtain ⟨hc,hs,ht,dc,dt,bs,bt,bt',bc⟩ := h
  have he := le_trans (norm_nonneg _) hc
  have hm := le_trans (norm_nonneg _) bs
  constructor
  · have eq : x.determinant + c*t =
        x.c₁*x.t₂ - (x.c₂-c)*x.t₁ - c*(x.t₁-t) := by
      unfold WardRead.determinant
      ring
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le (x.c₁*x.t₂) ((x.c₂-c)*x.t₁))
      (le_refl ‖c*(x.t₁-t)‖)).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have h₁ := mul_le_mul hc bt' (norm_nonneg _) he
    have h₂ := mul_le_mul dc bt (norm_nonneg _) he
    have h₃ := mul_le_mul bc dt (norm_nonneg _) hm
    linarith
  · unfold WardRead.numerator
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul hs bt (norm_nonneg _) he
    have h₂ := mul_le_mul bs ht (norm_nonneg _) hm
    linarith

theorem ward_residual (x : WardRead) (c t : ℂ) {e M D : ℝ}
    (h : x.approaches c t e M) (hD : 0 < D)
    (margin : D ≤ ‖c‖ * ‖t‖) (small : 6*e*M ≤ D) :
    D/2 ≤ ‖x.determinant‖ ∧ x.determinant ≠ 0 ∧
    ‖x.numerator/x.determinant‖ ≤ 4*e*M/D := by
  obtain ⟨h₁,h₂⟩ := ward_polynomials x c t h
  have low : D/2 ≤ ‖x.determinant‖ := by
    have hn := norm_sub_le (x.determinant+c*t) x.determinant
    rw [add_sub_cancel_left, norm_mul] at hn
    linarith
  have hn : 0 < ‖x.determinant‖ := by linarith
  refine ⟨low, norm_pos_iff.mp hn, ?_⟩
  rw [norm_div, div_le_div_iff₀ hn hD]
  have he : 0 ≤ 4*e*M := by linarith [norm_nonneg x.numerator]
  nlinarith [mul_le_mul_of_nonneg_left low he, mul_le_mul_of_nonneg_right h₂ hD.le]

#print axioms Overlap.SeaMass.WardRead
#print axioms Overlap.SeaMass.WardRead.determinant
#print axioms Overlap.SeaMass.WardRead.numerator
#print axioms Overlap.SeaMass.eliminate_mixing
#print axioms Overlap.SeaMass.coefficient_margin
#print axioms Overlap.SeaMass.both_weights
#print axioms Overlap.SeaMass.WardRead.approaches
#print axioms Overlap.SeaMass.ward_polynomials
#print axioms Overlap.SeaMass.ward_residual

end Overlap.SeaMass
