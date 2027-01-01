import B7ActualOldOriginalWilsonMajoranaGaugeConjugation432
import B7ActualOldOriginalAPShiftCutGauge432
import B7ActualOldPhysicalOrderedWordGauge432

/-! Actual original A AP cut-gauge coefficient client. Literal original
majoranaMatrix and original ordered physical word, no quotient. -/
noncomputable section
namespace B7ActualOldOriginalA
open XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge B7ActualOldVacuumTwoCut
open scoped Matrix
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem actual_A_majorana_cutMove (U:Config (2*P))(m:ℝ):
    majoranaMatrix (moved P hP U) m=
      groupMatrix (2*P) 4 (cutGauge P hP U)*majoranaMatrix U m*
        (groupMatrix (2*P) 4 (cutGauge P hP U))ᵀ:=by
  rw [actualA_majoranaFromShift (2*P) (moved P hP U) m,
    actualA_majoranaFromShift (2*P) U m]
  have ht:shift (moved P hP U)=fun μ=>physicalGaugeConj (2*P) (cutGauge P hP U) (shift U μ):=by
    funext μ
    exact actualA_shift_cutMove P hP U μ
  rw [ht,majoranaFromShift_congr,physicalGaugeConj_apply]

theorem actual_A_fieldWord_cutMove (U:Config (2*P))(m:ℝ)(k:ℕ)(f:Fin k→Slot (2*P)→ℂ):
    fieldWord (moved P hP U) m k
      (fun j=>groupMatrix (2*P) 4 (cutGauge P hP U)*ᵥ f j)=fieldWord U m k f:=by
  unfold fieldWord
  rw [actual_A_majorana_cutMove P hP U m]
  exact actualPhysicalWordGauge (2*P) k (cutGauge P hP U) (majoranaMatrix U m) f

end B7ActualOldOriginalA
#print axioms B7ActualOldOriginalA.actual_A_fieldWord_cutMove
