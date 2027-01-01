import B7ActualOldPhysicalShiftFullGauge432
import B7ActualOldVacuumTwoCutGauge432

/-! Literal original A antiperiodic physical shift with actual raw
two-cut gauge, no change to spin seam. -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldVacuumTwoCut
open scoped Matrix
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem actualA_shift_eq (U:Config (2*P))(μ:Fin 4):
    shift U μ=actualPhysicalShift (2*P) μ (fun x=>U (x,μ)) (fun x=>spinSeam x μ):=by
  ext i j
  rw [actualPhysicalShift_apply]
  rfl

theorem actualA_shift_cutMove (U:Config (2*P))(μ:Fin 4):
    shift (moved P hP U) μ=
      groupMatrix (2*P) 4 (cutGauge P hP U)*shift U μ*
        groupMatrix (2*P) 4 (fun x=>(cutGauge P hP U x)⁻¹):=by
  rw [actualA_shift_eq P (moved P hP U) μ,actualA_shift_eq P U μ]
  exact actualPhysicalShift_congr (2*P) μ (fun x=>U (x,μ)) (cutGauge P hP U) (fun x=>spinSeam x μ)

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.actualA_shift_cutMove
