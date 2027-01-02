import Step05ActualNativeSignedPhysicalParentPath432
import Step05ActualNativeSignedPolarBasis432
import Step05ActualNativeA0PhysicalRootKernel432
import Step05ActualNativeLiftedRelativeDistance432

/-! Coarse metric distortion of the actual signed affine channel measured
on the original fine periodic minimum radius. The proof takes an actual
shortest lifted relative displacement, uses the literal canonical path,
and pays the single negative stored predecessor. This lets the original
unsigned rooted bank at cell scale 1 price all signed channels with a
fixed fourfold decay reserve. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N M:ℕ+)
local instance signedDistN:NeZero N.val:=⟨N.ne_zero⟩
local instance signedDistM:NeZero M.val:=⟨M.ne_zero⟩
local instance signedDistMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

theorem rawTopNativeSignedFineRootDist432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (x:Site N.val)(q:S):
    dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (nativeCenteredParent (m:=M.val) L (rawTopNativeSignedStoredSlot432 N cut center h q).1.1)≤
      4*(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite q.1.1):ℝ)+1:=by
  classical
  let d:=XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite q.1.1)
  obtain ⟨z,hz,hzB⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec (toNativeSite x) (toNativeSite q.1.1)
  have hEnd:endSigned x (canonicalRoute z)=q.1.1:=by
    apply (Function.LeftInverse.injective (f:=actualA0OriginalNativeSiteCoord432) actualA0OriginalNativeSiteCoordInv432)
    funext j
    rw [actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net]
    have he(u:Site N.val):toNativeSite u j=actualA0OriginalNativeSiteCoord432 u j:=by
      unfold toNativeSite
      rw [←actualA0OriginalNativeCoordinateVal432]
      exact ZMod.natCast_zmod_val _
    rw [←he x,←he q.1.1]
    exact congrFun hz j
  have hLen:((canonicalRoute z).length:ℝ)≤4*(d:ℝ):=by
    rw [canonicalRoute_length]
    push_cast
    calc
      _≤∑j:Fin 4,(d:ℝ):=Finset.sum_le_sum (fun j _=>by
        have hj:=hzB j
        rw [←Int.natCast_natAbs] at hj
        exact_mod_cast (show (z j).natAbs≤d by exact_mod_cast hj))
      _=_:=by simp
  have hPath:=rawTopNativeSignedPhysicalParentPathDist432 N M L hNM cut center h x (canonicalRoute z)
  rw [hEnd] at hPath
  let a:=fun y:Site N.val=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h y)
  have hStep:dist (a q.1.1) (nativeCenteredParent (m:=M.val) L
      (rawTopNativeSignedStoredSlot432 N cut center h q).1.1)≤1:=by
    unfold a rawTopNativeSignedStoredSlot432
    split
    · simp
    · exact actualOldNativeParentStepDist432 L hNM _ (.inr (h.1 q.1.2))
  exact (dist_triangle _ (a q.1.1) _).trans (add_le_add (hPath.trans hLen) hStep)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineRootDist432
