import ActualOldNativeRecordTreePatchReachRebound432
import ActualOldRecordCrossingPhysicalFlatSquareRebound432
import ActualOldFlatIdentityRowWeightRebound432

/-! Actual old internal/crossing pointwise flat square, eliminating
BOTH the independent local lift geometry and square-face read cap.
The physical finite face bank is constructed from true root/path
geometry and has volume-independent cardinal for each actual fixed
record. Genuine selected column/row, analytic DQ and delayed
period/weakness receipts remain separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeInternalFlatPatchSquare432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (A:Cochain N.val)(e:Link N.val)(cd:ℝ)(hcd:0<cd)
    (hTree:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0)
    (hParent:physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2))
    (hPeriod:2*(4*(L-1))+1<N.val):
    let B:=4*(L-1)
    let R:=12*B+1
    let x:=actualOldNativeCenteredRoot432 L hL hNM e.1
    let F:=actualOldNativePositiveLocalFaceBank432 x R
    (A e)^2≤(384*((1+2*(4*(L-1):ℕ))*((R:ℝ)^2))^2/cd)*actualOldLocalFlatFineEnergy432 A F cd:=by
  let B:=4*(L-1)
  let R:=12*B+1
  let x:=actualOldNativeCenteredRoot432 L hL hNM e.1
  let F:=actualOldNativePositiveLocalFaceBank432 x R
  change (A e)^2≤(384*((1+2*(4*(L-1):ℕ))*((R:ℝ)^2))^2/cd)*actualOldLocalFlatFineEnergy432 A F cd
  apply actualOldLocalInternalPhysicalFlatSquare432 L hL hNM tag A x (actualOldNativeShortLift432 x B)
    F R cd hcd (actualOldNativePositiveLocalFaceBankRead432 x R) e hTree hParent
  intro f hf
  have h:=actualOldNativeInternalPatchReach432 L hL hNM tag e f hParent hf
  exact actualOldNativeShortLiftEdge432 x B f hPeriod h.1 h.2

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
theorem actualOldNativeRecordCrossingFlatPatchSquare432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain N.val)(e:Link N.val)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hTree:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0)
    (hRootL:D.rootL=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (hRootR:D.rootR=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
    (hPeriod:2*(actualOldRecordTreePatchRadius432 D)+1<N.val):
    let B:=actualOldRecordTreePatchRadius432 D
    let R:=12*B+1
    let F:=actualOldNativePositiveLocalFaceBank432 D.rootL R
    (A e)^2≤(768*((1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*(R:ℝ)^2)^2/cd)*
      actualOldLocalFlatFineEnergy432 A F cd+
      (768/κ)*actualOldLocalFlatNoiseEnergy432 D A κ:=by
  let B:=actualOldRecordTreePatchRadius432 D
  let R:=12*B+1
  let F:=actualOldNativePositiveLocalFaceBank432 D.rootL R
  change (A e)^2≤(768*((1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*(R:ℝ)^2)^2/cd)*
      actualOldLocalFlatFineEnergy432 A F cd+(768/κ)*actualOldLocalFlatNoiseEnergy432 D A κ
  exact actualOldRecordCrossingPhysicalFlatSquare432 L hL hNM tag D e A D.rootL
    (actualOldNativeShortLift432 D.rootL B) F R cd κ hcd hκ
    (actualOldNativePositiveLocalFaceBankRead432 D.rootL R) hTree hRootL hRootR
    (fun f hf=>by
      have h:=actualOldNativeRecordCrossingPatchReach432 L hL hNM tag D e f hRootL hRootR hf
      exact actualOldNativeShortLiftEdge432 D.rootL B f hPeriod h.1 h.2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInternalFlatPatchSquare432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRecordCrossingFlatPatchSquare432
