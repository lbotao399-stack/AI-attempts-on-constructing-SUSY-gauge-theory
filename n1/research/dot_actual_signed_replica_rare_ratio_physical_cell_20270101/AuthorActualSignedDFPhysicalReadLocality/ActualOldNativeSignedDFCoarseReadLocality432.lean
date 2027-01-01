import ActualOldNativeDFActualReadLocality432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldNativeSignedAffineCoordinateInverse432
/-! Actual signed DF external coarse physical read support. For a true
face, take the actual signed stored physical fine reads and their
centered parent links (including interior parents harmlessly).
Outside the actual original face potential the full physical DF
column is identically zero. Inside, the genuine variable negative
column prefactor's physical q is one of these same reads. Thus this
is the complete literal local support, not a global V derivative. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativePathJetPrice851 XuGap.ActualU1AdjointAlgebraU01
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432

def actualOldNativeSignedDFCoarseReads432(step:ActualOrdinaryHistoryStep)(h:H)
    (f:RegisteredFace N.val):Finset (Link M.val):=
  (actualOldOrdinaryFacePotential432 f).image (fun e=>
    let q:=actualOldNativeAffineSignedStored432 h e
    (physicalParent step.L q.1,q.2))

theorem actualOldNativeSignedDFPhysicalColumnOutside432(step:ActualOrdinaryHistoryStep)
    (V:Config M.val)(h:H)(f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hq:actualOldNativeAffineSignedStoredInv432 h q.1∉actualOldOrdinaryFacePotential432 f):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q=0:=by
  unfold actualOldNativeAllChannelPhysicalDF432 actualOldNativeAffinePhysicalColumn432
  dsimp only
  apply Finset.sum_eq_zero
  intro d _
  rw [actualOldNativeFinePhysicalReadOutside432 N _ f
    (actualOldNativeAffineSignedStoredInv432 h q.1,d) c hq,mul_zero]

theorem actualOldNativeSignedDFCoarseReadLocality432(step:ActualOrdinaryHistoryStep)
    (V W:Config M.val)(h:H)(f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hread:∀e∈actualOldNativeSignedDFCoarseReads432 (M:=M) step h f,V e=W e):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q=
      actualOldNativeAllChannelPhysicalDF432 (step:=step) W h f c q:=by
  let old:=actualOldNativeAffineSignedStoredInv432 h q.1
  by_cases ho:old∈actualOldOrdinaryFacePotential432 f
  · have hcopy(e:Link N.val)(he:e∈actualOldOrdinaryFacePotential432 f):
      centeredReplica step.L V (actualOldNativeAffineSignedStored432 h e)=
        centeredReplica step.L W (actualOldNativeAffineSignedStored432 h e):=by
      let p:=actualOldNativeAffineSignedStored432 h e
      have hp:(physicalParent (m:=M.val) step.L p.1,p.2)∈
          actualOldNativeSignedDFCoarseReads432 step h f:=
        Finset.mem_image.mpr ⟨e,he,rfl⟩
      unfold centeredReplica
      change (if _ then V (physicalParent step.L p.1,p.2) else 1)=
        (if _ then W (physicalParent step.L p.1,p.2) else 1)
      rw [hread _ hp]
    have hs(e:Link N.val)(he:e∈actualOldOrdinaryFacePotential432 f):
        actualOldNativeAffineSignedField432 (centeredReplica step.L V) h e=
          actualOldNativeAffineSignedField432 (centeredReplica step.L W) h e:=by
      unfold actualOldNativeAffineSignedField432
      rw [hcopy e he]
    have hq:actualOldNativeAffineSignedStored432 h old=q.1:=
      actualOldNativeAffineSignedStoredInvRight432 h q.1
    have hqV:centeredReplica step.L V q.1=centeredReplica step.L W q.1:=by
      simpa only [hq] using hcopy old ho
    unfold actualOldNativeAllChannelPhysicalDF432 actualOldNativeAffinePhysicalColumn432
    dsimp only
    apply Finset.sum_congr rfl
    intro d _
    rw [hqV,actualOldNativeDirectDFReadLocal432 N _ _ f (old,d) c hs]
  · rw [actualOldNativeSignedDFPhysicalColumnOutside432 step V h f c q ho,
      actualOldNativeSignedDFPhysicalColumnOutside432 step W h f c q ho]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDFPhysicalColumnOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDFCoarseReadLocality432
