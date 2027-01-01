import Step05ActualNativePhysicalPathDerivative432
import ActualOldNativeRawQLocalComplete432
import ActualOldNativeRawBasedMinUnique432
import ActualOldNativeProtectedRecordReadReachRebound432

/-! Literal actual finite based pair-bank words: preliminary route
from root, ordered pair route, reverse preliminary route of target.
Every numbered stored occurrence retained including inverse predecessor.
This is the exact bank read by the ambient frame equation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I]
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativeBasedPairDescriptors432(W:ActualFramePairRoutes n I FrameOrder)(x u:I)(o:FrameOrder):
    List (RawTopNativePhysicalDescriptor432 n):=
  rawTopNativePathDescriptors432 W.root (W.preliminary x)++
  rawTopNativePathDescriptors432 (W.site x) (W.pair x u o)++
  rawTopNativePathDescriptors432 (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u))

theorem rawTopNativeBasedPairDescriptorLength432(W:ActualFramePairRoutes n I FrameOrder)(x u:I)(o:FrameOrder):
    (rawTopNativeBasedPairDescriptors432 W x u o).length=
      (W.preliminary x).length+(W.pair x u o).length+(reverseGaugeRoute (W.preliminary u)).length:=by
  simp [rawTopNativeBasedPairDescriptors432,rawTopNativePathDescriptorLength432,Nat.add_assoc]

theorem rawTopNativeBasedPairDescriptorRead432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder)(A:V):
    let W:=actualOrderedFrameTable r lift σ
    actualFramePairMatrix (rawTopPhysicalRealFrame432 A 1) W 0 x u o=
      fundamental (rawTopNativeDescriptorProduct432 (rawTopNativeBasedPairDescriptors432 W x u o) A):=by
  intro W
  classical
  letI:Nonempty I:=⟨x⟩
  rw [←actualOldBasedPhysicalPairEntry432]
  congr 1
  unfold actualOldOrderedCompactBasedPair432 rawTopNativeBasedPairDescriptors432
  simp_rw [actualOldRawFramePathGroupAtZero432,rawTopNativeDescriptorProductAppend432,rawTopNativePathDescriptorProduct432] <;> rfl

theorem rawTopNativeBasedPairDescriptorCap432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(P:ℕ)
    (hLift:∀i j,|lift i j|≤(P:ℤ))(x u:I)(o:FrameOrder):
    (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o).length≤16*P:=by
  have hOne(i:I)(s:FrameOrder):(actualOrderedLiftRoute s (lift i)).length≤4*P:=by
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,P:=Finset.sum_le_sum (fun k _=>by
        have hh:=hLift i k
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp <;> ring
  have hPair:(actualOrderedLiftRoute o (lift u-lift x)).length≤8*P:=by
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (hLift x k)
        have hj:=abs_le.mp (hLift u k)
        have hh:|(lift u-lift x) k|≤(2:ℤ)*P:=by
          change |lift u k-lift x k|≤_
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp <;> ring
  rw [rawTopNativeBasedPairDescriptorLength432]
  change (actualOrderedLiftRoute σ (lift x)).length+(actualOrderedLiftRoute o (lift u-lift x)).length+
    (reverseGaugeRoute (actualOrderedLiftRoute σ (lift u))).length≤_
  rw [actualGaugeReverseRouteLength]
  exact (Nat.add_le_add (Nat.add_le_add (hOne x σ) hPair) (hOne u σ)).trans (by omega)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBasedPairDescriptorRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeBasedPairDescriptorLength432

#print axioms Step17Source.Occupied.Marked.rawTopNativeBasedPairDescriptorCap432
