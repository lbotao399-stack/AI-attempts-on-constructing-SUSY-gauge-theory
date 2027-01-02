import ActualOldNativeOutputBadClearance432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeH200NearSeedInnerWide432
import ActualOldNativeOrderedPlaquetteChord432
import ActualOldNativeAllChannelHeldEnergyBank432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualInnerUnionReserve851 XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualSelectedEnergyRoster851 XuGap.NativeSchwartz
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedCoarseV2N20270102 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedCoarseV2M20270102 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedCoarseV2Metric20270102 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(Ubar:Config N.val)(V Qbar:Config M.val)(cut:ℕ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
local notation "Bad"=>actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut
local notation "sites0"=>generatedSeedSites Xbar step.L id Sf Sn Bad
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
theorem actualOldNativeAnnularCoarseNearGood432 (r:ℝ)(hr:0≤r)
    (o:originalFullSeedComponent851 sites0 r)(h:ActualOldNativeAffineChannel432)(q:RegisteredFace M.val)
    (y:NativeSite M.val)(hy:nativeFullH200Mask sites0 r o y=true)
    (hyout:actualInnerUnionMask sites0 r o y=false)
    (hd:dist y (actualOldNativeOwnerCoarseAnchor432 h q)≤2*r):
    chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤v.tc:=by
  classical
  by_contra! hbig
  let qphys:=actualOldNativeAffineRegisteredFaceEquiv432 (n:=M.val) h q
  let x:=toNativeSite (actualOldNativeAffineSignedSite432 h q.1)
  change dist y x≤2*r at hd
  have hc:=actualOldNativeAffineRegisteredFaceChord432 h V q
  have hqphys:v.tc<chord ((Xbar).coarseGroup qphys):=by
    change v.tc<chord (plaquetteGroup V qphys.1 (orderedFaceAxis qphys.2 0) (orderedFaceAxis qphys.2 1))
    exact hbig.trans_le (le_of_eq hc)
  have hco:=actualOldNativeAffineRegisteredFaceCorner432 h q
  change actualOldNativeAffineSignedSite432 h q.1∈
    ({qphys.1,advance qphys.1 (orderedFaceAxis qphys.2 0),advance qphys.1 (orderedFaceAxis qphys.2 1),
      advance (advance qphys.1 (orderedFaceAxis qphys.2 0)) (orderedFaceAxis qphys.2 1)}:Finset (Site M.val)) at hco
  have hInc:x∈({toNativeSite qphys.1,toNativeSite (advance qphys.1 (orderedFaceAxis qphys.2 0)),
      toNativeSite (advance qphys.1 (orderedFaceAxis qphys.2 1)),
      toNativeSite (advance (advance qphys.1 (orderedFaceAxis qphys.2 0)) (orderedFaceAxis qphys.2 1))}:Finset (NativeSite M.val)):=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hco ⊢
    rcases hco with he|he|he|he
    · exact Or.inl (congrArg toNativeSite he)
    · exact Or.inr (Or.inl (congrArg toNativeSite he))
    · exact Or.inr (Or.inr (Or.inl (congrArg toNativeSite he)))
    · exact Or.inr (Or.inr (Or.inr (congrArg toNativeSite he)))
  have hBad:x∈Bad:=by
    unfold actualOldNativeOutputBadSites432
    exact Finset.mem_biUnion.mpr ⟨qphys,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqphys⟩,hInc⟩
  let sq:Seed:=⟨.inr (.inr x),by simp [actualChosenSeeds,hBad]⟩
  have hz:x∈sites0 sq:=by
    change x∈({x}:Finset (NativeSite M.val))
    simp
  have hi:=actualOldNativeH200NearSeedInnerWide432 sites0 r hr o y x sq hz hy hd
  rw [hyout] at hi
  contradiction

private def actualOwnerCoarseNearPair432(i j:Fin 4)(h:i<j):HistTwo:=
  ⟨{i,j},Finset.card_pair (ne_of_lt h)⟩

/-- Full true coarse plaquette ball in the signed coordinates of the
same owner anchor. A strong face would place that actual nearby
signed corner into the chosen Bad singleton, forcing the original
H200 point into its inner union. Both orientations included. -/
theorem actualOldNativeOwnerLocalCoarseEq106Reads432 (r:ℝ)(hr:0≤r)(htc:0≤v.tc)
    (o:originalFullSeedComponent851 sites0 r)(h:ActualOldNativeAffineChannel432)
    (y:NativeSite M.val)(hy:nativeFullH200Mask sites0 r o y=true)
    (hyout:actualInnerUnionMask sites0 r o y=false)
    (x:Site M.val)(hx:dist y (toNativeSite (actualOldNativeAffineSignedSite432 h x))≤2*r):
    ∀i j:Fin 4,chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) x i j)≤v.tc:=by
  classical
  apply actualOldNativeOrderedPlaquetteChord432 (actualOldNativeAffineSignedField432 V h) x v.tc htc
  intro i j hij
  let q:RegisteredFace M.val:=(x,actualOwnerCoarseNearPair432 i j hij)
  have hh:=actualOldNativeAnnularCoarseNearGood432 S step row v Ubar V Qbar cut Sf Sn r hr o h q y hy hyout hx
  have hi:orderedFaceAxis (actualOwnerCoarseNearPair432 i j hij) 0=i:=by
    simp [orderedFaceAxis,actualOwnerCoarseNearPair432,Finset.min'_pair,min_eq_left hij.le]
  have hj:orderedFaceAxis (actualOwnerCoarseNearPair432 i j hij) 1=j:=by
    simp [orderedFaceAxis,actualOwnerCoarseNearPair432,Finset.max'_pair,max_eq_right hij.le,show (1:Fin 2)≠0 by decide]
  change chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) x
    (orderedFaceAxis (actualOwnerCoarseNearPair432 i j hij) 0)
    (orderedFaceAxis (actualOwnerCoarseNearPair432 i j hij) 1))≤v.tc at hh
  rwa [hi,hj] at hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularCoarseNearGood432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLocalCoarseEq106Reads432
