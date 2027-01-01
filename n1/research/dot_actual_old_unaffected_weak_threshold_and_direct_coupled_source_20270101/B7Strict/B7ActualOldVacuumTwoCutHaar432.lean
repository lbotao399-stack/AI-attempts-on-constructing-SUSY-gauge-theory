import B7ActualOldVacuumTwoCutGauge432
import B7ActualOldRelativeGaugeSkewHaar432
import B7ActualOldNativeSameRawUndividedFiber432

/-! Original actual OA Gram plane independently retained crossing variables
and true remaining link skew; no holonomy deletion. Physical geometry from
twoCutGauge, normalized Haar from literal old group. Source-only draft. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldNativeDoubledNode B7ActualOldRelativeGaugeFiber
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

def isCut (e:Link (2*P)):Prop:=∃x:Spatial P,e=entry P hP x ∨ e=exit P hP x
abbrev Cut := {e:Link (2*P)//isCut P hP e}
abbrev Rest := {e:Link (2*P)//¬isCut P hP e}
local instance : Fintype (Cut P hP):=Fintype.ofFinite _
local instance : Fintype (Rest P hP):=Fintype.ofFinite _
local instance : Measure.IsMulRightInvariant gaugeHaar:=old_haar_right

def fillCut (c:Cut P hP→SU2):Config (2*P):=by
  classical
  exact fun e=>if h:isCut P hP e then c ⟨e,h⟩ else 1

theorem entry_isCut (x:Spatial P):isCut P hP (entry P hP x):=⟨x,Or.inl rfl⟩
theorem exit_isCut (x:Spatial P):isCut P hP (exit P hP x):=⟨x,Or.inr rfl⟩

theorem cutGauge_only_cut (U:Config (2*P))(x:Site (2*P)):
    cutGauge P hP U x=cutGauge P hP (fillCut P hP (fun e=>U e.1)) x:=by
  classical
  unfold cutGauge
  split
  · simp [fillCut,entry_isCut]
  · split
    · simp [fillCut,exit_isCut]
    · rfl

theorem fillCut_meas (e:Link (2*P)):
    Measurable (fun c:Cut P hP→SU2=>fillCut P hP c e):=by
  classical
  by_cases h:isCut P hP e
  · simpa [fillCut,h] using measurable_pi_apply (⟨e,h⟩:Cut P hP)
  · simp [fillCut,h]

theorem cutGauge_meas (x:Site (2*P)):
    Measurable (fun c:Cut P hP→SU2=>cutGauge P hP (fillCut P hP c) x):=by
  unfold cutGauge
  split
  · exact (fillCut_meas P hP _).inv
  · split
    · exact fillCut_meas P hP _
    · exact measurable_const

def cutPartition : Cut P hP⊕Rest P hP ≃ Link (2*P):=by
  classical
  exact Equiv.sumCompl (isCut P hP)

def leftCutGauge (c:Cut P hP→SU2):Rest P hP→SU2:=
  fun e=>cutGauge P hP (fillCut P hP c) e.1.1
def rightCutGauge (c:Cut P hP→SU2):Rest P hP→SU2:=
  fun e=>(cutGauge P hP (fillCut P hP c) (advance e.1.1 e.1.2))⁻¹
theorem leftCutGauge_meas:Measurable (leftCutGauge P hP):=
  measurable_pi_lambda _ (fun e=>cutGauge_meas P hP e.1.1)
theorem rightCutGauge_meas:Measurable (rightCutGauge P hP):=
  measurable_pi_lambda _ (fun e=>(cutGauge_meas P hP (advance e.1.1 e.1.2)).inv)
abbrev cutMeasure:Measure (Cut P hP→SU2):=Measure.pi (fun _=>gaugeHaar)
abbrev restMeasure:Measure (Rest P hP→SU2):=Measure.pi (fun _=>gaugeHaar)
local instance : IsProbabilityMeasure (cutMeasure P hP):=by unfold cutMeasure;infer_instance
local instance : IsProbabilityMeasure (restMeasure P hP):=by unfold restMeasure;infer_instance

def cutCoordinates:Config (2*P)≃ᵐ (Cut P hP→SU2)×(Rest P hP→SU2):=
  ((MeasurableEquiv.piCongrLeft (fun _ : Link (2*P)=>SU2) (cutPartition P hP)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Cut P hP⊕Rest P hP=>SU2))).trans
    (relativeGaugeEquiv (leftCutGauge P hP) (rightCutGauge P hP) (leftCutGauge_meas P hP) (rightCutGauge_meas P hP))

theorem actual_cut_coordinates_measure:
    MeasurePreserving (cutCoordinates P hP) (linkMeasure (2*P))
      ((cutMeasure P hP).prod (restMeasure P hP)):=by
  have h0:=(measurePreserving_piCongrLeft (fun _ : Link (2*P)=>gaugeHaar) (cutPartition P hP)).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Link (2*P)=>SU2) (cutPartition P hP))
  have h1:=measurePreserving_sumPiEquivProdPi (fun _ : Cut P hP⊕Rest P hP=>gaugeHaar)
  have h2:=relative_gauge_measure (cutMeasure P hP) (restMeasure P hP)
    (leftCutGauge P hP) (rightCutGauge P hP) (leftCutGauge_meas P hP) (rightCutGauge_meas P hP)
  convert h2.comp (h1.comp h0) using 1 <;> rfl

theorem cutCoordinates_first (U:Config (2*P))(e:Cut P hP):
    (cutCoordinates P hP U).1 e=U e.1:=rfl
theorem cutCoordinates_second (U:Config (2*P))(e:Rest P hP):
    (cutCoordinates P hP U).2 e=moved P hP U e.1:=by
  change cutGauge P hP (fillCut P hP (fun e=>U e.1)) e.1.1*U e.1*
    (cutGauge P hP (fillCut P hP (fun e=>U e.1)) (advance e.1.1 e.1.2))⁻¹=_
  rw [←cutGauge_only_cut P hP U,←cutGauge_only_cut P hP U]
  rfl

end B7ActualOldVacuumTwoCut
