import B7ActualOldDirectReferenceDQ432
import ActualOldRemotePredictorRouteSelected432

/-! The actual old ordinary protected DQ roster really contains a
root-to-root crossing sample: choose the original repeated centered
digit in EACH tuple entry, so total offset is exactly zero. This is
one actual sample, not an independently chosen diagnostic path.
The DQ record type name contains First but its N here is OLD raw
single-grid, as in B7ActualOldDirectReferenceDQ432. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualReplicaPlaquette851
noncomputable section

def actualOldZeroPredictorOffsetChoice432(L J:ℕ)(hL:0<L):
    ActualFirstVariableOffsetChoice L J:=
  fun _ _=>⟨(L-1)/2,by omega⟩

theorem actualOldZeroPredictorOffset432(L J:ℕ)(hL:0<L):
    actualFirstVariableOffset L J (actualOldZeroPredictorOffsetChoice432 L J hL)=0:=by
  funext j
  simp [actualOldZeroPredictorOffsetChoice432,actualFirstVariableOffset]

variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldDirectRootSpacingRead432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hL:0<L)
    (e:Link N.val)(he:e∈actualRouteReads D.rootL (List.replicate L (.inl D.axis))):
    e∈actualOldDirectReferenceDQReads432 N D:=by
  classical
  let d:=actualOldZeroPredictorOffsetChoice432 L J hL
  unfold actualOldDirectReferenceDQReads432 actualFirstProtectedCompleteMidReads432
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
  change e∈actualRouteReads (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
    (List.replicate L (.inl D.axis))
  rw [actualOldZeroPredictorOffset432 L J hL]
  simpa [canonicalRoute,axisRoute,endSigned] using he

theorem actualOldDirectDQCrossingRead432 {M:ℕ+}
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hL:0<L)
    (hRoots:physicalParent (m:=M.val) L D.rootR≠physicalParent L D.rootL):
    ∃e∈actualOldDirectReferenceDQReads432 N D,
      physicalParent (m:=M.val) L e.1≠physicalParent L (advance e.1 e.2):=by
  have hEnd:physicalParent (m:=M.val) L (endSigned D.rootL (List.replicate L (.inl D.axis)))≠
      physicalParent L D.rootL:=by simpa [D.rootSpacing] using hRoots
  obtain ⟨e,he,hCross⟩:=actualOldRouteCrossingRead432 L D.rootL (List.replicate L (.inl D.axis)) hEnd
  exact ⟨e,actualOldDirectRootSpacingRead432 D hL e he,hCross⟩

end
end Step17Source.Occupied.Marked
