import ActualOldNativeSelectedNoiseSeedClearance432
import ActualOldNativeAffectedInnerOwner432
import ActualOldNativeUnaffectedAnchor432
import ActualOldNativeSectorPartition432

/-! The original nonzero sector product forces every genuinely large
fine/noise source to be among the actual chosen seeds. The selected
signed noise row has a real active physical read in its original
complete potential. Its exact before-period physical radius transfers
canonical 10r seed clearance to the same signed coarse root, proving
the original unaffected-anchor condition on the actual original X.
No identification of a selection Boolean with weak-field by fiat. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (V:Config M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(Q:Config M.val)(cut:ℕ)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites"=>generatedSeedSites X step.L flag Sf Sn Bad

set_option maxHeartbeats 2000000 in
theorem actualOldNativeActiveCenterUnaffectedSector432
    (r:ℝ)(tree:Link N.val→Bool)(i:ActualOldOrdinaryNativeCol432 N)
    (hActive:i∈(actualOldOrdinaryNativeWindows432 N M step.L sites r tree).active)
    (χ:ℝ→ℝ)(aF aN A R:ℝ)(haF:0<aF)(haN:0<aN)(hAF:2*aF≤A)(hAN:2*aN≤A)
    (hχ:∀z,4≤z→χ z=0)
    (hSector:actualOldNativeOriginalSectorProduct432 S step row v U Ubar V Q cut Sf Sn χ aF aN≠0)
    (hR:R≤10*r):
    actualOldNativeUnaffectedAnchor432 S step row v U Ubar V Q cut
      (physicalParent (m:=M.val) step.L i.1.1) R A:=by
  classical
  obtain ⟨hFs,hNs⟩:=actualOldNativeOriginalSectorSmallFactors432 S step row v U Ubar V Q cut Sf Sn χ aF aN hSector
  have ha:actualActiveLink sites step.L r tree i.1=true:=by
    change i∈actualOldOrdinaryActiveCols432 N M step.L sites r tree at hActive
    exact (Finset.mem_filter.mp hActive).2
  have hq:toNativeSite (physicalParent (m:=M.val) step.L i.1.1)=nativeCenteredParent step.L i.1.1:=by
    funext k
    exact fromNativeSiteCoord _ k
  constructor
  · rintro ⟨p,hp,y,hy,hdy⟩
    have hpS:p∈Sf:=by
      by_contra h
      exact hFs p h (actualOldNativeMandatoryVeryLarge432 χ aF A _ haF hAF hχ hp)
    let s:=actualOldNativeInnerFineSeed432 Sf Sn Bad p hpS
    have hys:y∈sites s:=hy
    have hf:=(actualOldNativeActivePhysicalParentFar432 sites step.L r tree i.1 ha s y hys).1
    change dist (toNativeSite (physicalParent (m:=M.val) step.L i.1.1)) y≤R at hdy
    rw [hq] at hdy
    linarith
  · rintro ⟨p,hp,y,hy,hdy⟩
    have hpS:p∈Sn:=by
      by_contra h
      exact hNs p h (actualOldNativeMandatoryVeryLarge432 χ aN A _ haN hAN hχ hp)
    let s:=actualOldNativeInnerNoiseSeed432 Sf Sn Bad p hpS
    have hys:y∈sites s:=hy
    have hf:=(actualOldNativeActivePhysicalParentFar432 sites step.L r tree i.1 ha s y hys).1
    change dist (toNativeSite (physicalParent (m:=M.val) step.L i.1.1)) y≤R at hdy
    rw [hq] at hdy
    linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveCenterUnaffectedSector432
