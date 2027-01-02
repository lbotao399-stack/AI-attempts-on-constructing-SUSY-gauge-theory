import Step05ActualNativeSignedSiteCore432
import ActualOldNativeParentPathLipschitzRebound432

/-! The original full signed affine physical channel preserves
unit native parent displacement at every true signed path step.
Consequently a transported curvature leaf may grow its support
only by the actual ordered cover path length, not the volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N M:ℕ+)
local instance sPathN:NeZero N.val:=⟨N.ne_zero⟩
local instance sPathM:NeZero M.val:=⟨M.ne_zero⟩
local instance sPathMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeSignedPhysicalParentAdvanceDist432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (x:Site N.val)(j:Fin 4):
    dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
       (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h (advance x j)))≤1:=by
  rw [rawTopNativeSignedSiteAdvance432]
  split
  · exact actualOldNativeParentStepDist432 L hNM _ (.inl (h.1 j))
  · exact actualOldNativeParentStepDist432 L hNM _ (.inr (h.1 j))

theorem rawTopNativeSignedPhysicalParentStepDist432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (x:Site N.val)(s:Step):
    dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
       (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h (stepEnd x s)))≤1:=by
  cases s with
  | inl j=>exact rawTopNativeSignedPhysicalParentAdvanceDist432 N M L hNM cut center h x j
  | inr j=>
    have e:=rawTopNativeSignedPhysicalParentAdvanceDist432 N M L hNM cut center h (retreat x j) j
    rw [advance_retreat,dist_comm] at e
    exact e

theorem rawTopNativeSignedPhysicalParentPathDist432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (x:Site N.val)(p:List Step):
    dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
       (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h (endSigned x p)))≤(p.length:ℝ):=by
  induction p generalizing x with
  | nil=>simp [endSigned]
  | cons s p ih=>
    let a:=fun x:Site N.val=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)
    change dist (a x) (a (endSigned (stepEnd x s) p))≤_
    have h1:=rawTopNativeSignedPhysicalParentStepDist432 N M L hNM cut center h x s
    have h2:=ih (stepEnd x s)
    have ht:=dist_triangle (a x) (a (stepEnd x s)) (a (endSigned (stepEnd x s) p))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPhysicalParentPathDist432
