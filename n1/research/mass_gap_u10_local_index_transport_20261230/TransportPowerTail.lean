import XuGap.TransportMaximal

/-! Scale every integer threshold by its own mass power, with a common price. -/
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

theorem edge_power {M : ℝ} (hm : 0 < m) (hM : 0 < M) (n : ℕ) :
    Real.exp (Real.log (M/m) * ((n:ℝ)+1) / 2) *
      (m/M) ^ (((n:ℝ)+1) / 2) = 1 := by
  rw [Real.rpow_def_of_pos (div_pos hm hM), ← Real.exp_add,
    Real.log_div hM.ne' hm.ne', Real.log_div hm.ne' hM.ne',
    show (Real.log M - Real.log m)*((n:ℝ)+1) / 2 +
      (Real.log m - Real.log M)*(((n:ℝ)+1)/2) = 0 by ring, Real.exp_zero]

theorem uniform_sectors {M C : ℝ} (hm : 0 < m) (h : m ≤ M)
    (hc : charged r m (Real.log (M/m)) ≤ C) (n : ℕ) :
    1 - window r m (segment n) ≤ C * (m/M) ^ (((n:ℝ)+1)/2) := by
  have hM := hm.trans_le h
  have ht := Real.log_nonneg ((one_le_div hm).mpr h)
  have hx := (charged_tail r m hm ht n).trans hc
  apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (Real.log (M/m) * ((n:ℝ)+1) / 2))).mp
  rw [mul_left_comm _ C, edge_power m hm hM, mul_one]
  exact hx

theorem four_sectors {M C : ℝ} (hm : 0 < m) (h : m ≤ M)
    (hc : charged r m (Real.log (M/m)) ≤ C) (k : ℕ) :
    1 - window r m (segment (4*k+3)) ≤ C * ((m/M)^2)^(k+1) := by
  have ha := uniform_sectors r m hm h hc (4*k+3)
  have hb : (((4*k+3:ℕ):ℝ)+1)/2 = ((2*(k+1):ℕ):ℝ) := by push_cast; ring
  rw [hb, Real.rpow_natCast, pow_mul] at ha
  exact ha

#print axioms XuGap.LocalIndex.edge_power
#print axioms XuGap.LocalIndex.uniform_sectors
#print axioms XuGap.LocalIndex.four_sectors

end XuGap.LocalIndex
end
