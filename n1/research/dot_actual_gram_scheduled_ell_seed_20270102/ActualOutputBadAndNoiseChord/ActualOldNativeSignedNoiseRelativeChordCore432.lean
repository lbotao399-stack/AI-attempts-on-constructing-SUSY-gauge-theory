import ActualOldNativeSignedAffineCoordinates432
import OriginalActualRepairPathCompatibility851
/-! Exact original stored physical signed coarse noise link; reverse
orientation conjugates the inverse of the same relative link, hence
no branch/covariance or raw predictor reindex is required. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option maxHeartbeats 1200000
variable {m:ℕ}[NeZero m]
theorem actualOldNativeSignedNoiseRelativeChord432
    (V Q:Config m)(h:ActualOldNativeAffineChannel432)(e:Link m):
    chord (actualOldNativeAffineSignedField432 V h e*(actualOldNativeAffineSignedField432 Q h e)⁻¹)=
      chord (V (actualOldNativeAffineSignedStored432 h e)*(Q (actualOldNativeAffineSignedStored432 h e))⁻¹):=by
  unfold actualOldNativeAffineSignedField432
  by_cases hs:h.2 e.2=true
  · simp only [hs,if_true]
  · have hfalse:h.2 e.2=false:=Bool.eq_false_iff.mpr hs
    simp only [hfalse,Bool.false_eq_true,if_false,inv_inv]
    let x:=V (actualOldNativeAffineSignedStored432 h e)
    let y:=Q (actualOldNativeAffineSignedStored432 h e)
    change chord (x⁻¹*y)=chord (x*y⁻¹)
    rw [show x⁻¹*y=x⁻¹*(x*y⁻¹)⁻¹*(x⁻¹)⁻¹ by group,chordConj,chordInv]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseRelativeChord432
