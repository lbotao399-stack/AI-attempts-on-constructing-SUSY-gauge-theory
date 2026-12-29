import XuGap.ActualU03ScalarResetPrice948

/-! Exact physical scalar price on the original inverse coupling
band at the same y. No independent normalization may replace the
positive Haar bond reading or the fixed flat precision and Gram logs. -/
noncomputable section
namespace XuGap.ActualU03ScalarBetaBand948
open XuGap.ActualU03ScalarResetPrice948

theorem beta_log_bound (β y : ℝ) (hβ:1≤β) (hy:1≤y) (hband:β≤3*y/2):
    0≤Real.log β ∧ Real.log β ≤ 1+Real.log y := by
  have hb:0<β:=by linarith
  have hp:0<y:=by linarith
  have hz:0<(3/2:ℝ)*y:=by positivity
  have h : Real.log β≤Real.log ((3/2:ℝ)*y) :=
    Real.strictMonoOn_log.monotoneOn hb hz (by linarith)
  rw [Real.log_mul (by norm_num: (3/2:ℝ)≠0) hp.ne'] at h
  have hh:=Real.log_le_sub_one_of_pos (by norm_num:0<(3/2:ℝ))
  exact ⟨Real.log_nonneg hβ,by linarith⟩

theorem bond_price (β Z d D y:ℝ) (hβ:1≤β) (hy:1≤y) (hband:β≤3*y/2)
    (hd:0<d) (hD:0<D)
    (hlo : d*β^(-(3:ℝ)/2) ≤ Z)
    (hhi : Z ≤ D*β^(-(3:ℝ)/2)) :
    |Real.log Z| ≤ (|Real.log d|+|Real.log D|+3/2)*(1+Real.log y) := by
  obtain ⟨hβ0,hβ1⟩:=beta_log_bound β y hβ hy hband
  obtain ⟨lo,hi⟩:=bond_log β Z d D (by linarith) hd hD hlo hhi
  have hd' : -|Real.log d|≤Real.log d := neg_abs_le _
  have hD' : Real.log D≤|Real.log D| := le_abs_self _
  have hy' := Real.log_nonneg hy
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (abs_nonneg (Real.log d)) hy',mul_nonneg (abs_nonneg (Real.log D)) hy',
               abs_nonneg (Real.log D)]
  · nlinarith [mul_nonneg (abs_nonneg (Real.log d)) hy',mul_nonneg (abs_nonneg (Real.log D)) hy',
               abs_nonneg (Real.log d)]

theorem chart_price (β j₀ y:ℝ) (hβ:1≤β) (hy:1≤y) (hband:β≤3*y/2) (hj:0<j₀):
    |Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)|≤
    ((3/2:ℝ)*(|Real.log (2*Real.pi)|+1)+|Real.log j₀|)*(1+Real.log y) := by
  obtain ⟨hβ0,hβ1⟩:=beta_log_bound β y hβ hy hband
  have hy' := Real.log_nonneg hy
  rw [chart_log β j₀ (by linarith) hj]
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le (Real.log (2*Real.pi)),neg_abs_le (Real.log j₀),
               mul_nonneg (abs_nonneg (Real.log (2*Real.pi))) hy',
               mul_nonneg (abs_nonneg (Real.log j₀)) hy']
  · nlinarith [le_abs_self (Real.log (2*Real.pi)),le_abs_self (Real.log j₀),
               mul_nonneg (abs_nonneg (Real.log (2*Real.pi))) hy',
               mul_nonneg (abs_nonneg (Real.log j₀)) hy']

end XuGap.ActualU03ScalarBetaBand948
end

#print axioms XuGap.ActualU03ScalarBetaBand948.beta_log_bound
#print axioms XuGap.ActualU03ScalarBetaBand948.bond_price
#print axioms XuGap.ActualU03ScalarBetaBand948.chart_price
