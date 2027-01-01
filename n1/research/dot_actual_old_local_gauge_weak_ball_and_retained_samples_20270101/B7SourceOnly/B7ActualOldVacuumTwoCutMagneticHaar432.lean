import B7ActualOldVacuumTwoCutHaar432
import B7ActualOldVacuumTwoCutMagneticGauge432

/-! Actual original current-axis Ω and other spatial seam cut Haar
skew, including deck-conjugated RIGHT endpoint. Same independent
period links, not an independent doubled field. Source-only draft. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldNativeDoubledNode B7ActualOldRelativeGaugeFiber
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]
local instance : Fintype (Cut P hP):=Fintype.ofFinite _
local instance : Fintype (Rest P hP):=Fintype.ofFinite _
local instance : Measure.IsMulRightInvariant gaugeHaar:=old_haar_right
local instance : IsProbabilityMeasure (cutMeasure P hP):=by unfold cutMeasure;infer_instance
local instance : IsProbabilityMeasure (restMeasure P hP):=by unfold restMeasure;infer_instance

variable (Ω:Fin 4→SU2)

theorem cutGaugeSeam_only_cut (U:Config (2*P))(x:Site (2*P)):
    cutGaugeSeam P hP Ω U x=cutGaugeSeam P hP Ω (fillCut P hP (fun e=>U e.1)) x:=by
  classical
  unfold cutGaugeSeam
  split
  · simp [fillCut,entry_isCut]
  · split
    · simp [fillCut,exit_isCut]
    · rfl

theorem cutGaugeSeam_meas (x:Site (2*P)):
    Measurable (fun c:Cut P hP→SU2=>cutGaugeSeam P hP Ω (fillCut P hP c) x):=by
  unfold cutGaugeSeam
  split
  · exact (fillCut_meas P hP _).inv
  · split
    · exact (measurable_const.mul (fillCut_meas P hP _)).mul measurable_const
    · exact measurable_const

theorem endpointGaugeSeam_meas (e:Link (2*P)):
    Measurable (fun c:Cut P hP→SU2=>endpointGauge P Ω (cutGaugeSeam P hP Ω (fillCut P hP c)) e):=by
  unfold endpointGauge
  split
  · exact (measurable_const.mul (cutGaugeSeam_meas P hP Ω _)).mul measurable_const
  · exact cutGaugeSeam_meas P hP Ω _

def leftSeamCutGauge (c:Cut P hP→SU2):Rest P hP→SU2:=
  fun e=>cutGaugeSeam P hP Ω (fillCut P hP c) e.1.1
def rightSeamCutGauge (c:Cut P hP→SU2):Rest P hP→SU2:=
  fun e=>(endpointGauge P Ω (cutGaugeSeam P hP Ω (fillCut P hP c)) e.1)⁻¹
theorem leftSeamCutGauge_meas:Measurable (leftSeamCutGauge P hP Ω):=
  measurable_pi_lambda _ (fun e=>cutGaugeSeam_meas P hP Ω e.1.1)
theorem rightSeamCutGauge_meas:Measurable (rightSeamCutGauge P hP Ω):=
  measurable_pi_lambda _ (fun e=>(endpointGaugeSeam_meas P hP Ω e.1).inv)

def seamCutCoordinates:Config (2*P)≃ᵐ (Cut P hP→SU2)×(Rest P hP→SU2):=
  ((MeasurableEquiv.piCongrLeft (fun _ : Link (2*P)=>SU2) (cutPartition P hP)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Cut P hP⊕Rest P hP=>SU2))).trans
    (relativeGaugeEquiv (leftSeamCutGauge P hP Ω) (rightSeamCutGauge P hP Ω)
      (leftSeamCutGauge_meas P hP Ω) (rightSeamCutGauge_meas P hP Ω))

theorem actual_seam_cut_coordinates_measure:
    MeasurePreserving (seamCutCoordinates P hP Ω) (linkMeasure (2*P))
      ((cutMeasure P hP).prod (restMeasure P hP)):=by
  have h0:=(measurePreserving_piCongrLeft (fun _ : Link (2*P)=>gaugeHaar) (cutPartition P hP)).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Link (2*P)=>SU2) (cutPartition P hP))
  have h1:=measurePreserving_sumPiEquivProdPi (fun _ : Cut P hP⊕Rest P hP=>gaugeHaar)
  have h2:=relative_gauge_measure (cutMeasure P hP) (restMeasure P hP)
    (leftSeamCutGauge P hP Ω) (rightSeamCutGauge P hP Ω)
    (leftSeamCutGauge_meas P hP Ω) (rightSeamCutGauge_meas P hP Ω)
  convert h2.comp (h1.comp h0) using 1 <;> rfl

theorem seamCutCoordinates_second (U:Config (2*P))(e:Rest P hP):
    (seamCutCoordinates P hP Ω U).2 e=movedSeam P hP Ω U e.1:=by
  change cutGaugeSeam P hP Ω (fillCut P hP (fun e=>U e.1)) e.1.1*U e.1*
    (endpointGauge P Ω (cutGaugeSeam P hP Ω (fillCut P hP (fun e=>U e.1))) e.1)⁻¹=_
  have h:cutGaugeSeam P hP Ω (fillCut P hP (fun e=>U e.1))=cutGaugeSeam P hP Ω U:=by
    funext x
    exact (cutGaugeSeam_only_cut P hP Ω U x).symm
  rw [h]
  rfl

end B7ActualOldVacuumTwoCut
