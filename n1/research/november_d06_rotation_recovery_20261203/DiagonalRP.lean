import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace DiagonalRP

theorem open_gap (c : ℝ) (hc : c < 3/4) : 1 < 4-4*c := by linarith

theorem product_error (a b aa bb e : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h₁ : |a-aa| ≤ e) (h₂ : |b-bb| ≤ e)
    (he : 0 ≤ e) (he' : e ≤ 1) :
    |a*b-aa*bb| ≤ 3*e := by
  have haa : |aa| ≤ 1+e := by
    have h : |aa| = |a+(aa-a)| := by congr 1; ring
    rw [h]
    have h' : |aa-a| ≤ e := by simpa only [abs_sub_comm] using h₁
    have h'' := abs_add_le a (aa-a)
    linarith only [h'',ha,h']
  have t₁ : |(a-aa)*b| ≤ e := by
    rw [abs_mul]
    calc
      |a-aa| * |b| ≤ e * |b| := mul_le_mul_of_nonneg_right h₁ (abs_nonneg b)
      _ ≤ e*1 := mul_le_mul_of_nonneg_left hb he
      _ = e := by ring
  have t₂ : |aa*(b-bb)| ≤ 2*e := by
    rw [abs_mul]
    calc
      |aa| * |b-bb| ≤ (1+e) * |b-bb| := mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ ≤ (1+e)*e := mul_le_mul_of_nonneg_left h₂ (by linarith)
      _ ≤ 2*e := by
        apply mul_le_mul_of_nonneg_right _ he
        linarith
  have hf : a*b-aa*bb=(a-aa)*b+aa*(b-bb) := by ring
  rw [hf]
  have h := abs_add_le ((a-aa)*b) (aa*(b-bb))
  linarith only [h,t₁,t₂]

theorem open_exact_witness :
    ((-52825918978130623696866872:ℝ)+22896000000000000000000)
      /4000000000000000000000000000000 < -1/1000000 := by norm_num

theorem periodic_interval_upper :
    (-8434195905435456:ℝ)/1000000000000000000 < -1/1000 := by norm_num

theorem zero_sum_periodic :
    (-24:ℤ)+419-32-1574+221-10+1000=0 := by norm_num

#print axioms open_gap
#print axioms product_error
#print axioms open_exact_witness
#print axioms periodic_interval_upper
#print axioms zero_sum_periodic
end DiagonalRP
