import ActualOldNativeSelectedNoiseSeedClearance432
import ActualOldNativeAllChannelSupportRadius432

/-! Exact fine counterpart of existing selected noise clearance. The
actual generated selector may be triggered by a reached face, rather
than the row face itself. Retain the true canonical route of length
at most cut and the actual four face-link reads, including signed
stored predecessor, before transferring the active physical clearance. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
include hNM

set_option maxHeartbeats 1500000 in
theorem actualPaperSelectedFineAnchorFar432
    (cut:ℕ)(h:H)(f:RegisteredFace N.val)
    (hsel:actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut h f=true)
    (s:Seed)(y:NativeSite M.val)(hy:y∈sites s):
    10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2<
      dist (nativeCenteredParent (m:=M.val) step.L
        (actualOldNativeAffineSignedSite432 h f.1)) y:=by
  classical
  unfold actualOldNativeAffineSelectFine432 actualGeneratedSelectedRow at hsel
  obtain ⟨e,he,ha⟩:=of_decide_eq_true hsel
  obtain ⟨old,ho,heq⟩:=Finset.mem_image.mp he
  have ho':old∈(actualOldNativeAffineReachedFineFaces432 cut f).biUnion actualOldOrdinaryFacePotential432:=ho
  obtain ⟨g,hg,hp⟩:=Finset.mem_biUnion.mp ho'
  have hfg:actualOldNativeReach432 f.1 g.1 cut:=by
    unfold actualOldNativeAffineReachedFineFaces432 at hg
    rcases Finset.mem_insert.mp hg with hgf|hgf
    · subst g
      exact ⟨[],by simp,rfl⟩
    · obtain ⟨z,hz,hend⟩:=(Finset.mem_filter.mp hgf).2
      exact ⟨canonicalRoute (boundedLiftVector cut z),hz,hend⟩
  have hread:=actualOldNativeReachTrans432 f.1 g.1 old.1 cut 4 hfg
    (actualOldDirectFaceReadReach432 g old hp).1
  have hd:=actualOldNativeSignedStoredParentDist432 step.L step.hL hNM h f.1 old (cut+4) hread
  rw [heq] at hd
  have hf:10*r<dist (nativeCenteredParent (m:=M.val) step.L e.1) y:=
    (actualOldNativeActivePhysicalParentFar432 sites step.L r tree e ha s y hy).1
  have ht:=dist_triangle (nativeCenteredParent (m:=M.val) step.L e.1)
    (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)) y
  rw [dist_comm (nativeCenteredParent (m:=M.val) step.L e.1)
    (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))] at ht
  linarith

theorem actualPaperSelectedFineLocalBallSeedClearance432
    (cut:ℕ)(h:H)(f:RegisteredFace N.val)
    (hsel:actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut h f=true)
    (z:NativeSite M.val)(R:ℝ)
    (hz:dist (nativeCenteredParent (m:=M.val) step.L
        (actualOldNativeAffineSignedSite432 h f.1)) z≤R)
    (s:Seed)(y:NativeSite M.val)(hy:y∈sites s):
    10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2-R<dist z y:=by
  have hs:=actualPaperSelectedFineAnchorFar432 (hNM:=hNM) sites r tree cut h f hsel s y hy
  have ht:=dist_triangle (nativeCenteredParent (m:=M.val) step.L
    (actualOldNativeAffineSignedSite432 h f.1)) z y
  linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperSelectedFineAnchorFar432
#print axioms Step17Source.Occupied.Marked.actualPaperSelectedFineLocalBallSeedClearance432
