import ActualOldSignedNativeCenteredReplicaMove432
import ActualOldPhysicalCompactClipCovariance432
import OriginalActualCommonTreeGauge851

/-! Literal signed covariance of the actual OLD aligned fine
reference, preserving the distinct raw smooth column and
physical repaired input. Same actual tree and same actual
coarse centered replica. No inferred interchange of Borel
repair at unchanged auxiliary frame. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairClippedField851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualCommonTreeGauge851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
local notation "A"=>actualOldSignedNativeOrientedStart432 cut h
local notation "pull"=>fun U=>actualOldOrdinarySignedNativeField432 N cut U h

theorem actualOldSignedPhysicalGaugeFrame432(U:Config N.val)(g:Site N.val→SU2):
    pull (gaugeFrame g U)=gaugeFrame (fun x=>g(A x)) (pull U):=by
  funext e
  rcases e with ⟨x,i⟩
  have he:=actualOldSignedNativeStepEnd432 cut h x (.inl i)
  by_cases hi:h.2 i
  · simp [actualOldNativeSignedStoredValue432,actualOldSignedNativePositiveStored432,
      gaugeFrame,actualOldSignedPhysicalStep432,stepEnd,hi] at he ⊢
    rw [he]
  · simp [actualOldNativeSignedStoredValue432,actualOldSignedNativePositiveStored432,
      gaugeFrame,actualOldSignedPhysicalStep432,stepEnd,hi] at he ⊢
    rw [he,advance_retreat]
    group

theorem actualOldSignedPhysicalClippedField432(U R:Config N.val)(d0:ℝ)(χ:ℝ→ℝ):
    pull (clippedField U R d0 χ)=clippedField (pull U) (pull R) d0 χ:=by
  funext e
  by_cases hi:h.2 e.2
  · simp [actualOldNativeSignedStoredValue432,clippedField,hi]
  · simp only [actualOldNativeSignedStoredValue432,clippedField,if_neg hi,inv_inv]
    exact (actualOldPhysicalCompactClipReversedLink432 _ _ d0 χ).symm

section Fine
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
  (hodd:2*((L-1)/2)=L-1)
  (cutC:Paper.Lattice M)
local notation "pullC"=>fun U=>actualOldOrdinarySignedNativeField432 M cutC U h

theorem actualOldSignedPhysicalRepairedFine432
    (U:Config N.val)(W:Config M.val)(g:Site N.val→SU2)(d0:ℝ)(χ:ℝ→ℝ):
    pull (repairedFine L W U g d0 χ)=
      repairedFine L (pullC W) (pull U) (fun x=>g(A x)) d0 χ:=by
  unfold repairedFine
  rw [actualOldSignedPhysicalGaugeFrame432,actualOldSignedPhysicalClippedField432,
    actualOldSignedPhysicalGaugeFrame432,
    actualOldSignedNativeCenteredReplica432 L hL hNM hodd cut cutC h]

def actualOldNativeCommonForest432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (t:Site M.val→FrameOrder):CommonForest N.val where
  root:=(actualOldNativeAuxiliaryForest432 L hL hNM t).root
  route:=(actualOldNativeAuxiliaryForest432 L hL hNM t).route
  endpoint:=(actualOldNativeAuxiliaryForest432 L hL hNM t).endpoint
  rootPath:=(actualOldNativeAuxiliaryForest432 L hL hNM t).rootPath

local notation "F"=>actualOldNativeCommonForest432 L hL hNM
local notation "T"=>actualOldSignedTreeTagEquiv432 cutC h

theorem actualOldSignedPhysicalCommonUndo432(t:Site M.val→FrameOrder)
    (U:Config N.val)(x:Site N.val):
    undoTree (pull U) (F t) x=undoTree U (F(T t)) (A x):=by
  exact actualOldSignedTreeUndoFrame432 L hL hNM hodd cut cutC h t U x

theorem actualOldSignedPhysicalRelativeTree432(t:Site M.val→FrameOrder)
    (U V:Config N.val)(x:Site N.val):
    relTree (pull U) (pull V) (F t) x=relTree U V (F(T t)) (A x):=by
  unfold relTree
  rw [actualOldSignedPhysicalCommonUndo432,actualOldSignedPhysicalCommonUndo432]

theorem actualOldSignedPhysicalAlignedFine432(t:Site M.val→FrameOrder)
    (U V:Config N.val)(W:Config M.val)(d0:ℝ)(χ:ℝ→ℝ):
    commonFine L (pullC W) (pull U) (pull V) (F t) d0 χ=
      pull (commonFine L W U V (F(T t)) d0 χ):=by
  unfold commonFine
  rw [actualOldSignedPhysicalGaugeFrame432,actualOldSignedPhysicalRepairedFine432 L hL hNM hodd cutC]
  simp_rw [←actualOldSignedPhysicalRelativeTree432 L hL hNM hodd cut cutC h,
    ←actualOldSignedPhysicalCommonUndo432 L hL hNM hodd cut cutC h]

theorem actualOldSignedPhysicalRawColumn432(t:Site M.val→FrameOrder)
    (U:Config N.val)(W:Config M.val)(d0:ℝ)(χ:ℝ→ℝ):
    rawColumn L (pullC W) (pull U) (F t) d0 χ=
      pull (rawColumn L W U (F(T t)) d0 χ):=by
  unfold rawColumn
  rw [actualOldSignedPhysicalRepairedFine432 L hL hNM hodd cutC]
  simp_rw [←actualOldSignedPhysicalCommonUndo432 L hL hNM hodd cut cutC h]

end Fine
end
end Step17Source.Occupied.Marked
