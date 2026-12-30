import XuGap.TransportPhysical

/-! A fixed interval of integers gives a lower bound on any real ray. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)
variable {J : ℕ} {A B : ℂ} {D E : ℝ}

def rayShift := Real.log 2 / 2

def rayLoss (J : ℕ) (s : ℝ) := Real.log 2 + |s| * J / 2

theorem point_floor (J : ℕ) (s : ℝ) (q : ℤ) :
    Real.exp (-(|s| * J/2)) * (if q ∈ segment J then (1:ℝ) else 0) ≤
      Real.exp (s * (q:ℝ) / 2) := by
  by_cases h : q ∈ segment J
  · rw [if_pos h, mul_one, Real.exp_le_exp]
    have ha : |q| ≤ (J:ℤ) := by
      simp only [segment, Finset.mem_Icc] at h
      exact abs_le.mpr h
    have hb : |(q:ℝ)| ≤ (J:ℝ) := by exact_mod_cast ha
    have hc := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
    rw [← abs_mul] at hc
    linarith only [(abs_le.mp hc).1]
  rw [if_neg h, mul_zero]
  exact (Real.exp_pos _).le

theorem lower_response (hm : 0 < m) (hw : 1/2 ≤ window r m (segment J)) (s : ℝ) :
    Real.exp (-rayLoss J s) ≤ response r m s := by
  have hi := window_int r m hm (segment J)
  calc
    _ = Real.exp (-(|s| * J/2)) * (1/2) := by
      rw [rayLoss, neg_add_rev, Real.exp_add, Real.exp_neg (Real.log 2),
          Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]
    _ ≤ Real.exp (-(|s| * J/2)) * window r m (segment J) :=
      mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
    _ ≤ response r m s := by
      rw [response_eq r m hm, window, ← integral_const_mul]
      exact integral_mono (hi.const_mul _) (exp_int r m hm s)
        (fun _ => point_floor J s _)

theorem lower_quadratic (hm : 0 < m) (hw : 1/2 ≤ window r m (segment J))
    {s : ℝ} (hr : residual r m A B 1 E s) :
    -(E + rayLoss J s) ≤ quadratic A.re B.re s := by
  have ha := Real.exp_le_exp.mp ((lower_response r m hm hw s).trans (restore_real r m hm hr))
  linarith only [ha]

#print axioms XuGap.LocalIndex.rayShift
#print axioms XuGap.LocalIndex.rayLoss
#print axioms XuGap.LocalIndex.point_floor
#print axioms XuGap.LocalIndex.lower_response
#print axioms XuGap.LocalIndex.lower_quadratic

end XuGap.LocalIndex
end
