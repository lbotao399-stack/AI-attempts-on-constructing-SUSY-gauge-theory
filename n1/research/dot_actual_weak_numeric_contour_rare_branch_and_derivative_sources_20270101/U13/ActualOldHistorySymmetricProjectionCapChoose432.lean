import ActualOldHistorySymmetricProjectionStripDirectPrice432

/-! Explicit positive cap smallness chosen only after fixed
current spin history/rate, using actual Fourier geometric
error envelope. No uniformity over growing smoothing order.
Native source-only. -/
namespace Step17Source.Occupied.Marked
open scoped ENNReal
noncomputable section

def actualOldHistoryBandErrorStripConstant432(C ε K:ℝ):ℝ:=
  32*C^2*K*(actualOldHistoryBandPolySpare432 ε)^2*
      (actualOldHistoryLiftExpMass432 ε)^2

def actualOldHistoryBandChooseCap432(C ε K:ℝ):ℝ:=
  1/(12*(1+actualOldHistoryBandErrorStripConstant432 C ε K))

theorem actualOldHistoryBandChooseCapPositive432(C ε K:ℝ)(hK:0≤K):
    0<actualOldHistoryBandChooseCap432 C ε K:=by
  unfold actualOldHistoryBandChooseCap432 actualOldHistoryBandErrorStripConstant432
  positivity

theorem actualOldHistoryBandChooseCapError432(C ε K η:ℝ)(hK:0≤K)
    (hη:0<η)(hcap:η≤actualOldHistoryBandChooseCap432 C ε K):
    3*ENNReal.ofReal (32*C^2*K*η*(actualOldHistoryBandPolySpare432 ε)^2*
      (actualOldHistoryLiftExpMass432 ε)^2)≤1/4:=by
  let B:=actualOldHistoryBandErrorStripConstant432 C ε K
  have hB:0≤B:=by unfold B actualOldHistoryBandErrorStripConstant432;positivity
  have hh:3*B*η≤1/4:=calc
    _≤3*B*(1/(12*(1+B))):=mul_le_mul_of_nonneg_left hcap (by positivity)
    _≤_:=by
      rw [mul_one_div]
      apply (div_le_iff₀ (show 0<12*(1+B) by positivity)).2
      nlinarith
  have hEq:32*C^2*K*η*(actualOldHistoryBandPolySpare432 ε)^2*
      (actualOldHistoryLiftExpMass432 ε)^2=B*η:=by unfold B actualOldHistoryBandErrorStripConstant432;ring
  rw [hEq,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ)),←mul_assoc]
  exact ENNReal.ofReal_le_ofReal hh

end Step17Source.Occupied.Marked
