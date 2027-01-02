import ActualOldNativeRawBasedMinUnique432
import ActualOldNativeSinePathQuadraticCore432
/-! Actual ordered based physical group transport has local 3K chord
bound using true root/pair paths, with no raw tag type. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldPhysicalBasedChordBound432(U:Config n)(x:Site n)(lift:I→LiftVector)(σ:FrameOrder)(K:ℕ)(α:ℝ)(hα:0≤α)
    (hPair:∀i j o,(actualOrderedLiftRoute o (lift j-lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (lift i)).length≤K)
    (hP:∀i j o,∀f∈actualRouteReads (endSigned x (canonicalRoute (lift i))) (actualOrderedLiftRoute o (lift j-lift i)),chord (U f)≤α)
    (hR:∀i o,∀f∈actualRouteReads x (actualOrderedLiftRoute o (lift i)),chord (U f)≤α)
    (i j:I)(o:FrameOrder):
    chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable x lift σ) i j o)≤3*(K:ℝ)*α:=by
  unfold actualOldOrderedCompactBasedPair432
  simp only [actualOldRawFramePathGroupAtZero432,actualOrderedFrameTable]
  rw [actualOldNativeSignedReverseTransport432]
  let p:=signedTransport U x (actualOrderedLiftRoute σ (lift i))
  let q:=signedTransport U (endSigned x (canonicalRoute (lift i))) (actualOrderedLiftRoute o (lift j-lift i))
  let r:=signedTransport U x (actualOrderedLiftRoute σ (lift j))
  change chord (p*q*r⁻¹)≤_
  have h1:chord p≤(K:ℝ)*α:=
    (actualOldLocalWeakRouteChord432 _ _ _ α hα (hR i σ)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hRoot i σ) hα)
  have h2:chord q≤(K:ℝ)*α:=
    (actualOldLocalWeakRouteChord432 _ _ _ α hα (hP i j o)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hPair i j o) hα)
  have h3:chord r≤(K:ℝ)*α:=
    (actualOldLocalWeakRouteChord432 _ _ _ α hα (hR j σ)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hRoot j σ) hα)
  have h12:=nativeChordMul p q
  have hh:=nativeChordMul (p*q) r⁻¹
  rw [chordInv] at hh
  linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalBasedChordBound432
