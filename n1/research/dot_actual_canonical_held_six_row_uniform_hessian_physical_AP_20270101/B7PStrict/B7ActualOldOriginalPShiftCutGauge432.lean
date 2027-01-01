import B7ActualOldPhysicalShiftFullGauge432
import B7ActualOldOriginalPGaugeDensityMove432

/-! Original auxiliary magnetic period P physical shift, exact original
seamLink including Ω and periodic spin. Source-only target. -/
noncomputable section
namespace B7ActualOldOriginalP
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldVacuumTwoCut B7ActualOldPhysicalColorGauge
open scoped Matrix
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem originalP_shift_eq (U:Config (2*P))(μ:Fin 4):
    Magnetic.shift U μ=
      actualPhysicalShift (2*P) μ (fun x=>Magnetic.seamLink U x μ) (fun _=>1):=by
  ext i j
  simp [Magnetic.shift,actualPhysicalShift_apply]

theorem originalP_shift_cutMove (U:Config (2*P))(μ:Fin 4):
    Magnetic.shift (movedSeam P hP Magnetic.omega U) μ=
      groupMatrix (2*P) 4 (cutGaugeSeam P hP Magnetic.omega U)*Magnetic.shift U μ*
        groupMatrix (2*P) 4 (fun x=>(cutGaugeSeam P hP Magnetic.omega U x)⁻¹):=by
  rw [originalP_shift_eq P (movedSeam P hP Magnetic.omega U) μ,originalP_shift_eq P U μ]
  have h:(fun x=>Magnetic.seamLink (movedSeam P hP Magnetic.omega U) x μ)=
      fun x=>cutGaugeSeam P hP Magnetic.omega U x*Magnetic.seamLink U x μ*
        (cutGaugeSeam P hP Magnetic.omega U (advance x μ))⁻¹:=by
    funext x
    exact originalSeamLink_moved P hP U x μ
  rw [h,actualPhysicalShift_congr]

end B7ActualOldOriginalP
