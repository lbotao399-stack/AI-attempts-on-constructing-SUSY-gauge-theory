import Step05ActualNativeTwoStageInsertedWord432

/-! True two-stage physical ordered word only reads the actual stored
link occurrences, simultaneously in the external and inner strike.
No shortest path, no support inferred from abstract derivative data. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeSignedRootedPredictor851
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X

theorem rawTopNativeTwoStageWordLocal432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(p q:Y)
    (h:∀d∈ds,∀c:Fin 3,p.1 (d.1,c)=q.1 (d.1,c)∧p.2 (d.1,c)=q.2 (d.1,c)):
    rawTopNativeTwoStageWordMatrix432 U ds p=rawTopNativeTwoStageWordMatrix432 U ds q:=by
  rw [rawTopNativeTwoStageWordMatrixGroup432,rawTopNativeTwoStageWordMatrixGroup432]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro d hd
  have h1:(fun c:Fin 3=>p.1 (d.1,c))=(fun c:Fin 3=>q.1 (d.1,c)):=funext fun c=>(h d hd c).1
  have h2:(fun c:Fin 3=>p.2 (d.1,c))=(fun c:Fin 3=>q.2 (d.1,c)):=funext fun c=>(h d hd c).2
  unfold rawTopNativeInsertedDescriptorGroup432 actualOldPhysicalInsertedField432
  rw [h1,h2]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageWordLocal432
