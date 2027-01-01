import Step05ActualNativeInsertedPathUniformOrder432
import OriginalActualReplicaPlaquetteRebound851

/-! Exact sparse external copied field + independent inner fine
mark. On a noncrossing fine link the centered replica is identity,
but the occurrence must be kept when the true inner mark reads it.
Filter only occurrences with neither external crossing nor marked
fine link. Ordered multiplicities remain, including negative reads. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "A"=>ActualFrameInput n

def rawTopNativeCopiedFineMarkKeep432(L:ℕ)(e:Link n)(d:RawTopNativePhysicalDescriptor432 n):Bool:=
  decide (crosses L d.1.1 d.1.2 ∨ d.1=e)

def rawTopNativeCopiedFineMarkDescriptors432(L:ℕ)(e:Link n)(ds:List (RawTopNativePhysicalDescriptor432 n)):
    List (RawTopNativePhysicalDescriptor432 n):=
  ds.filter (rawTopNativeCopiedFineMarkKeep432 L e)

theorem rawTopNativeCopiedFineMarkInteriorIdentity432(L:ℕ)(V:Config m)(e:Link n)(a:A)
    (ha:∀l:Link n,l≠e→∀c:Fin 3,a (l,c)=0)(d:RawTopNativePhysicalDescriptor432 n)
    (hd:rawTopNativeCopiedFineMarkKeep432 L e d=false):
    rawTopNativeInsertedDescriptorGroup432 (centeredReplica (n:=n) L V) d a=1:=by
  have hnot:¬(crosses L d.1.1 d.1.2 ∨ d.1=e):=of_decide_eq_false hd
  have hz:(fun c:Fin 3=>a (d.1,c))=0:=funext fun c=>ha d.1 (fun h=>hnot (Or.inr h)) c
  have hc:¬crosses L d.1.1 d.1.2:=fun h=>hnot (Or.inl h)
  unfold rawTopNativeInsertedDescriptorGroup432 actualOldPhysicalInsertedField432
  rw [hz,actualOldFrameExpGroupZero432]
  unfold centeredReplica
  simp [hc]

theorem rawTopNativeCopiedFineMarkWord432(L:ℕ)(V:Config m)(e:Link n)(a:A)
    (ha:∀l:Link n,l≠e→∀c:Fin 3,a (l,c)=0)(ds:List (RawTopNativePhysicalDescriptor432 n)):
    rawTopNativeInsertedWordMatrix432 (centeredReplica (n:=n) L V) ds a=
      rawTopNativeInsertedWordMatrix432 (centeredReplica (n:=n) L V) (rawTopNativeCopiedFineMarkDescriptors432 L e ds) a:=by
  rw [rawTopNativeInsertedWordMatrixGroup432,rawTopNativeInsertedWordMatrixGroup432]
  congr 1
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    unfold rawTopNativeCopiedFineMarkDescriptors432 at ih ⊢
    rw [List.filter_cons]
    by_cases h:rawTopNativeCopiedFineMarkKeep432 L e d=true
    · simp [h,ih]
    · have hf:rawTopNativeCopiedFineMarkKeep432 L e d=false:=Bool.eq_false_of_not_eq_true h
      rw [hf]
      simp only [List.map_cons,List.prod_cons,Bool.false_eq_true,if_false]
      rw [rawTopNativeCopiedFineMarkInteriorIdentity432 L V e a ha d hf,one_mul,ih]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkInteriorIdentity432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkWord432
