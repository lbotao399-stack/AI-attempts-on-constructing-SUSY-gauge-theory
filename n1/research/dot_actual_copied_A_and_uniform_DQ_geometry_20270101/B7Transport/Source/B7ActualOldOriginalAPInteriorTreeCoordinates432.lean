import B7ActualOldOriginalAPCommonInteriorTree432
import B7ActualOldRelativeGaugeSkewHaar432
import B7ActualOldNativeSameRawUndividedFiber432

/-! Exact common interior tree coordinate split and two genuine Haar
triangular gauge changes. Both use the same tree gauge read; the P
non-tree endpoint is deck-conjugated on true seam links only. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Periodic MeasureTheory
open B7ActualOldRelativeGaugeFiber B7ActualOldNativeDoubledNode
variable {n:ℕ}[NeZero n]

abbrev ITreeEdge (n:ℕ)[NeZero n]:={e:Link n//interiorTree e}
abbrev IFreeEdge (n:ℕ)[NeZero n]:={e:Link n//¬interiorTree e}
local instance:Fintype (ITreeEdge n):=Fintype.ofFinite _
local instance:Fintype (IFreeEdge n):=Fintype.ofFinite _
local instance:Measure.IsMulRightInvariant gaugeHaar:=old_haar_right

def interiorTreePartition:ITreeEdge n⊕IFreeEdge n≃Link n:=by
  classical
  exact Equiv.sumCompl interiorTree

def fillInteriorTree (t:ITreeEdge n→SU2):Config n:=by
  classical
  exact fun e=>if h:interiorTree e then t ⟨e,h⟩ else 1

theorem interiorGaugeFuel_treeRead_congr (U V:Config n)(h:∀e,interiorTree e→U e=V e)(k:ℕ)(z:Site n):
    interiorGaugeFuel U k z=interiorGaugeFuel V k z:=by
  induction k generalizing z with
  | zero=>rfl
  | succ k ih=>
    simp only [interiorGaugeFuel]
    split
    · next hh=>rw [ih,h _ ⟨hh,rfl⟩]
    · rfl

theorem interiorGauge_treeRead (U:Config n)(z:Site n):
    interiorGauge U z=interiorGauge (fillInteriorTree (fun e=>U e.1)) z:=by
  unfold interiorGauge
  apply interiorGaugeFuel_treeRead_congr
  intro e he;simp [fillInteriorTree,he]

theorem fillInteriorTree_meas (e:Link n):Measurable (fun t:ITreeEdge n→SU2=>fillInteriorTree t e):=by
  classical
  by_cases h:interiorTree e
  · simpa [fillInteriorTree,h] using measurable_pi_apply (⟨e,h⟩:ITreeEdge n)
  · simp [fillInteriorTree,h]

theorem interiorGaugeFuel_meas (k:ℕ)(z:Site n):Measurable (fun t:ITreeEdge n→SU2=>interiorGaugeFuel (fillInteriorTree t) k z):=by
  induction k generalizing z with
  | zero=>simp [interiorGaugeFuel]
  | succ k ih=>
    by_cases h:(interiorTreeDirs z).Nonempty
    · simp only [interiorGaugeFuel,dif_pos h]
      exact (ih _).mul ((fillInteriorTree_meas (z,interiorTreeDir z h)).inv)
    · simp [interiorGaugeFuel,h]

theorem interiorGauge_meas (z:Site n):Measurable (fun t:ITreeEdge n→SU2=>interiorGauge (fillInteriorTree t) z):=
  interiorGaugeFuel_meas _ _

def interiorLeft (t:ITreeEdge n→SU2):IFreeEdge n→SU2:=fun e=>interiorGauge (fillInteriorTree t) e.1.1

def interiorARight (t:ITreeEdge n→SU2):IFreeEdge n→SU2:=fun e=>(interiorGauge (fillInteriorTree t) (advance e.1.1 e.1.2))⁻¹

def interiorPRight (t:ITreeEdge n→SU2):IFreeEdge n→SU2:=fun e=>
    step e.1.1 e.1.2*(interiorGauge (fillInteriorTree t) (advance e.1.1 e.1.2))⁻¹*(step e.1.1 e.1.2)⁻¹

theorem interiorLeft_meas:Measurable (interiorLeft (n:=n)):=measurable_pi_lambda _ (fun e=>interiorGauge_meas e.1.1)
theorem interiorARight_meas:Measurable (interiorARight (n:=n)):=measurable_pi_lambda _ (fun e=>(interiorGauge_meas (advance e.1.1 e.1.2)).inv)
theorem interiorPRight_meas:Measurable (interiorPRight (n:=n)):=
  measurable_pi_lambda _ (fun e=>(measurable_const.mul (interiorGauge_meas (advance e.1.1 e.1.2)).inv).mul measurable_const)

abbrev interiorTreeMeasure:Measure (ITreeEdge n→SU2):=Measure.pi (fun _=>gaugeHaar)
abbrev interiorFreeMeasure:Measure (IFreeEdge n→SU2):=Measure.pi (fun _=>gaugeHaar)
local instance:IsProbabilityMeasure (interiorTreeMeasure (n:=n)):=by unfold interiorTreeMeasure;infer_instance
local instance:IsProbabilityMeasure (interiorFreeMeasure (n:=n)):=by unfold interiorFreeMeasure;infer_instance

def interiorBaseCoordinates:Config n≃ᵐ (ITreeEdge n→SU2)×(IFreeEdge n→SU2):=
  (MeasurableEquiv.piCongrLeft (fun _:Link n=>SU2) interiorTreePartition).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _:ITreeEdge n⊕IFreeEdge n=>SU2))

def interiorACoordinates:Config n≃ᵐ (ITreeEdge n→SU2)×(IFreeEdge n→SU2):=
  interiorBaseCoordinates.trans (relativeGaugeEquiv interiorLeft interiorARight interiorLeft_meas interiorARight_meas)

def interiorPCoordinates:Config n≃ᵐ (ITreeEdge n→SU2)×(IFreeEdge n→SU2):=
  interiorBaseCoordinates.trans (relativeGaugeEquiv interiorLeft interiorPRight interiorLeft_meas interiorPRight_meas)

theorem interiorBaseCoordinates_Haar:MeasurePreserving (interiorBaseCoordinates (n:=n)) (linkMeasure n)
    ((interiorTreeMeasure (n:=n)).prod interiorFreeMeasure):=by
  have h0:=(measurePreserving_piCongrLeft (fun _:Link n=>gaugeHaar) (interiorTreePartition (n:=n))).symm
    (MeasurableEquiv.piCongrLeft (fun _:Link n=>SU2) interiorTreePartition)
  have h1:=measurePreserving_sumPiEquivProdPi (fun _:ITreeEdge n⊕IFreeEdge n=>gaugeHaar)
  convert h1.comp h0 using 1 <;> rfl

theorem actual_interiorA_Haar:MeasurePreserving (interiorACoordinates (n:=n)) (linkMeasure n)
    ((interiorTreeMeasure (n:=n)).prod interiorFreeMeasure):=by
  have h2:=relative_gauge_measure (interiorTreeMeasure (n:=n)) (interiorFreeMeasure (n:=n)) interiorLeft interiorARight interiorLeft_meas interiorARight_meas
  exact h2.comp interiorBaseCoordinates_Haar

theorem actual_interiorP_Haar:MeasurePreserving (interiorPCoordinates (n:=n)) (linkMeasure n)
    ((interiorTreeMeasure (n:=n)).prod interiorFreeMeasure):=by
  have h2:=relative_gauge_measure (interiorTreeMeasure (n:=n)) (interiorFreeMeasure (n:=n)) interiorLeft interiorPRight interiorLeft_meas interiorPRight_meas
  exact h2.comp interiorBaseCoordinates_Haar

theorem interiorACoordinates_first (U:Config n)(e:ITreeEdge n):(interiorACoordinates U).1 e=U e.1:=rfl
theorem interiorPCoordinates_first (U:Config n)(e:ITreeEdge n):(interiorPCoordinates U).1 e=U e.1:=rfl

theorem interiorACoordinates_second (U:Config n)(e:IFreeEdge n):(interiorACoordinates U).2 e=rawGaugeMove (interiorGauge U) U e.1:=by
  change interiorGauge (fillInteriorTree (fun e=>U e.1)) e.1.1*U e.1*(interiorGauge (fillInteriorTree (fun e=>U e.1)) (advance e.1.1 e.1.2))⁻¹=_
  rw [←interiorGauge_treeRead U,←interiorGauge_treeRead U];rfl

theorem interiorPCoordinates_second (U:Config n)(e:IFreeEdge n):(interiorPCoordinates U).2 e=rawMagneticGaugeMove (interiorGauge U) U e.1:=by
  change interiorGauge (fillInteriorTree (fun e=>U e.1)) e.1.1*U e.1*(step e.1.1 e.1.2*(interiorGauge (fillInteriorTree (fun e=>U e.1)) (advance e.1.1 e.1.2))⁻¹*(step e.1.1 e.1.2)⁻¹)=_
  rw [←interiorGauge_treeRead U,←interiorGauge_treeRead U]
  unfold rawMagneticGaugeMove;group
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_interiorA_Haar
#print axioms B7ActualOldOriginalObsGauge.actual_interiorP_Haar
#print axioms B7ActualOldOriginalObsGauge.interiorPCoordinates_second
