import ActualOldNativeAffineSignedReplicaCommute432
import ActualPaperNativeCopiedReadFactors432
import Step05ActualNativeInsertedPathUniformOrder432
/-! Exact all-H physical copied path descriptor list. Commute actual
signed centeredReplica, then map each actual retained coarse read to
its original physical stored link, toggling orientation if the signed
axis is negative. This preserves multiplicities and actual order.
Valid for EVERY physical V, hence no frozen variable-base adjoint
when ordered marks are inserted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "H"=>ActualOldNativeAffineChannel432

def actualOldNativeAffineSignedDescriptor432(h:H)(d:Link m×Bool):Link m×Bool:=
  (actualOldNativeAffineSignedStored432 h d.1,if h.2 d.1.2 then d.2 else !d.2)

theorem actualOldNativeAffineSignedDescriptorFactor432(V:Config m)(h:H)(d:Link m×Bool):
    actualPaperCopiedReadFactor432 (actualOldNativeAffineSignedField432 V h) d=
      actualPaperCopiedReadFactor432 V (actualOldNativeAffineSignedDescriptor432 h d):=by
  rcases d with ⟨e,s⟩
  cases s <;> by_cases hh:h.2 e.2=true <;>
    simp [actualPaperCopiedReadFactor432,actualOldNativeAffineSignedField432,
      actualOldNativeAffineSignedDescriptor432,hh]

def actualOldNativeSignedCopiedDescriptors432(L:ℕ)(h:H)(x:Site n)(p:List Step):
    List (RawTopNativePhysicalDescriptor432 m):=
  (actualPaperCopiedReadFactors432 L x p).map (actualOldNativeAffineSignedDescriptor432 h)

theorem actualOldNativeSignedCopiedDescriptorsLength432(L:ℕ)(h:H)(x:Site n)(p:List Step):
    (actualOldNativeSignedCopiedDescriptors432 (m:=m) L h x p).length=
      actualPaperReplicaPathCrossingReads432 L x p:=by
  simp [actualOldNativeSignedCopiedDescriptors432,actualPaperCopiedReadFactorsLength432]

theorem actualOldNativeSignedCopiedDescriptorWord432(L:ℕ)(hL:0<L)(hOdd:L%2=1)(hn:n=L*m)
    (V:Config m)(h:H)(x:Site n)(p:List Step)(a:ActualFrameInput m):
    fundamental (signedTransport
      (actualOldNativeAffineSignedField432
        (centeredReplica (n:=n) L (actualOldPhysicalInsertedField432 V a)) h) x p)=
      rawTopNativeInsertedWordMatrix432 V (actualOldNativeSignedCopiedDescriptors432 L h x p) a:=by
  rw [actualOldNativeAffineSignedReplicaCommute432 L hL hOdd hn h,
    actualPaperCopiedReadFactorsWord432,rawTopNativeInsertedWordMatrixGroup432]
  congr 1
  unfold actualOldNativeSignedCopiedDescriptors432
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro d _
  rw [actualOldNativeAffineSignedDescriptorFactor432]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedDescriptorFactor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedDescriptorsLength432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedDescriptorWord432
