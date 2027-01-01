import B7ActualOldOriginalWilsonMajoranaGaugeConjugation432
import B7ActualOldOriginalPShiftCutGauge432
import B7ActualOldPhysicalOrderedWordGauge432

/-! Exact original P physical majorana and fieldWord under true magnetic
cut gauge, periodic spin and retained Ω. Source-only target imports. -/
noncomputable section
namespace B7ActualOldOriginalP
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge B7ActualOldVacuumTwoCut
open scoped Matrix
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem originalP_majoranaFromShift (U:Config (2*P))(m:ℝ):
    Magnetic.majorana U m=majoranaFromShift (2*P) (Magnetic.shift U) m:=rfl

theorem originalP_majorana_cutMove (U:Config (2*P))(m:ℝ):
    Magnetic.majorana (movedSeam P hP Magnetic.omega U) m=
      groupMatrix (2*P) 4 (cutGaugeSeam P hP Magnetic.omega U)*Magnetic.majorana U m*
        (groupMatrix (2*P) 4 (cutGaugeSeam P hP Magnetic.omega U))ᵀ:=by
  rw [originalP_majoranaFromShift P (movedSeam P hP Magnetic.omega U) m,
    originalP_majoranaFromShift P U m]
  have ht:Magnetic.shift (movedSeam P hP Magnetic.omega U)=
    fun μ=>physicalGaugeConj (2*P) (cutGaugeSeam P hP Magnetic.omega U) (Magnetic.shift U μ):=by
    funext μ
    exact originalP_shift_cutMove P hP U μ
  rw [ht,majoranaFromShift_congr,physicalGaugeConj_apply]

theorem originalP_fieldWord_cutMove (U:Config (2*P))(m:ℝ)(k:ℕ)(f:Fin k→Slot (2*P)→ℂ):
    Magnetic.fieldWord (movedSeam P hP Magnetic.omega U) m k
      (fun j=>groupMatrix (2*P) 4 (cutGaugeSeam P hP Magnetic.omega U)*ᵥ f j)=Magnetic.fieldWord U m k f:=by
  unfold Magnetic.fieldWord
  rw [originalP_majorana_cutMove P hP U m]
  exact actualPhysicalWordGauge (2*P) k (cutGaugeSeam P hP Magnetic.omega U) (Magnetic.majorana U m) f

end B7ActualOldOriginalP
