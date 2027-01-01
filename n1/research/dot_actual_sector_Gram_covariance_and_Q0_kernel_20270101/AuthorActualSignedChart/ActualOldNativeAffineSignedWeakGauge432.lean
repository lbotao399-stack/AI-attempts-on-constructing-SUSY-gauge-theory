import ActualOldNativeAllChannelSupportRadius432
import ActualOldLocalGaugeStoredTransportCore432
/-! Exact signed action on actual stored gauge field. Pull back a
single genuine original weak gauge along the signed site map; negative
directions use the same physical predecessor and group inverse, so
the local chord magnitude is unchanged. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
noncomputable section
set_option maxHeartbeats 1000000
variable {n:ℕ}[NeZero n]
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site

theorem actualOldNativeAffineSignedSiteAdvance432
    (h:ActualOldNativeAffineChannel432)(x:PS n)(i:Fin 4):
    actualOldNativeAffineSignedSite432 h (advance x i)=
      if h.2 i then advance (actualOldNativeAffineSignedSite432 h x) (h.1 i)
      else retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i):=by
  by_cases hi:h.2 i=true
  · rw [if_pos hi]
    apply siteCoordInjective
    intro j
    change actualOldNativeCoord432 (actualOldNativeAffineSignedSite432 h (advance x i)) j=
      actualOldNativeCoord432 (advance (actualOldNativeAffineSignedSite432 h x) (h.1 i)) j
    rw [actualOldNativeCoordAdvance432]
    unfold actualOldNativeCoord432 actualOldNativeAffineSignedSite432
    rw [fromNativeSiteCoord,fromNativeSiteCoord]
    change (if h.2 (h.1.symm j) then actualOldNativeCoord432 (advance x i) (h.1.symm j)
        else -actualOldNativeCoord432 (advance x i) (h.1.symm j))=
      (if h.2 (h.1.symm j) then actualOldNativeCoord432 x (h.1.symm j)
        else -actualOldNativeCoord432 x (h.1.symm j))+(if h.1 i=j then 1 else 0)
    rw [actualOldNativeCoordAdvance432]
    by_cases hj:h.1 i=j
    · subst j;simp [hi]
    · have hh:i≠h.1.symm j:=fun he=>hj (by rw [he,h.1.apply_symm_apply])
      simp [hh,hj]
  · have hf:h.2 i=false:=Bool.eq_false_iff.mpr hi
    simp only [hf,Bool.false_eq_true,if_false]
    apply siteCoordInjective
    intro j
    change actualOldNativeCoord432 (actualOldNativeAffineSignedSite432 h (advance x i)) j=
      actualOldNativeCoord432 (retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i)) j
    rw [actualOldNativeCoordRetreat432]
    unfold actualOldNativeCoord432 actualOldNativeAffineSignedSite432
    rw [fromNativeSiteCoord,fromNativeSiteCoord]
    change (if h.2 (h.1.symm j) then actualOldNativeCoord432 (advance x i) (h.1.symm j)
        else -actualOldNativeCoord432 (advance x i) (h.1.symm j))=
      (if h.2 (h.1.symm j) then actualOldNativeCoord432 x (h.1.symm j)
        else -actualOldNativeCoord432 x (h.1.symm j))-(if h.1 i=j then 1 else 0)
    rw [actualOldNativeCoordAdvance432]
    by_cases hj:h.1 i=j
    · subst j;simp [hf];ring
    · have hh:i≠h.1.symm j:=fun he=>hj (by rw [he,h.1.apply_symm_apply])
      simp [hh,hj]

theorem actualOldNativeAffineSignedGaugeField432
    (h:ActualOldNativeAffineChannel432)(U:Config n)(g:PS n→SU2)(e:Link n):
    actualOldLocalGaugeField432 (g∘actualOldNativeAffineSignedSite432 h)
      (actualOldNativeAffineSignedField432 U h) e=
    actualOldNativeAffineSignedField432 (actualOldLocalGaugeField432 g U) h e:=by
  rcases e with ⟨x,i⟩
  unfold actualOldLocalGaugeField432 actualOldNativeAffineSignedField432 actualOldNativeAffineSignedStored432
  simp only [Function.comp_apply]
  rw [actualOldNativeAffineSignedSiteAdvance432]
  by_cases hi:h.2 i=true
  · simp [hi]
  · have hf:h.2 i=false:=Bool.eq_false_iff.mpr hi
    simp [hf,advance_retreat]
    group

theorem actualOldNativeAffineSignedWeakChord432
    (h:ActualOldNativeAffineChannel432)(U:Config n)(g:PS n→SU2)(e:Link n):
    chord (actualOldLocalGaugeField432 (g∘actualOldNativeAffineSignedSite432 h)
      (actualOldNativeAffineSignedField432 U h) e)=
    chord (actualOldLocalGaugeField432 g U (actualOldNativeAffineSignedStored432 h e)):=by
  rw [actualOldNativeAffineSignedGaugeField432]
  unfold actualOldNativeAffineSignedField432
  split
  · rfl
  · exact chordInv _

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedSiteAdvance432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedGaugeField432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedWeakChord432
