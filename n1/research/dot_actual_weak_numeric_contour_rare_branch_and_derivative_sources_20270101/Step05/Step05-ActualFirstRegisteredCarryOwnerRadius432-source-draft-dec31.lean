import Step05ActualFirstSignedCompoundRootParent432
import Step05ActualFirstRegisteredCoarseCoefOwnerRadius432

/-! Direct actual nonzero first M_f and M_n physical retained
route owner radius. Numerical rows use copied Ubar / true W
with exact physical Fourier labels, no invented matrix support. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
variable (N M:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (h:ActualFirstSignedChannel432)
local notation "C" => RegisteredFace M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
variable (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
  (hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
  (U Ubar:Config(N*2).val)(W:Config M.val)(Q:RB→SU2)(R:ℕ)
local notation "X" => registeredFirstInput N M hc sc step v cutF cutN U Ubar W Q R
local notation "AnchorF" => actualFirstRawSignedPhysicalOrientedAnchor432 N M step.L cutN cutF (cutN+1) h
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
local notation "AnchorB" => fun b:RB=>actualOldSignedCoarseAnchor432 cutOut h b.1
open XuGap.ActualSixPhysicalRows851

theorem actualFirstRegisteredMfOwnerRadius432(p:FC RF)(q:CC C)
    (hne:X.M (.inl p) q≠0):dist (AnchorF p.1) (AnchorC q.1)≤(R:ℝ):=by
  classical
  change registeredFirstMf N M hc sc step cutF cutN Ubar R p.1.1 q.1.1
    (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1)
    p.2.2 q.2.2≠0 at hne
  let px:=siteEquiv (N*2) cutF p.1.1
  let mid:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N px)
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL mid)
  let e:=registeredHardParity N px
  have hterm:∃u:Fin 4→Fin(2*R+1),
      let z:=boundedLiftVector R u
      let route:=canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ))
      registeredCellHit (nativeCenteredParent (m:=M.val) step.L mid) z q.1.1∧route.length≤R:=by
    by_contra! hno
    apply hne
    unfold registeredFirstMf
    apply Finset.sum_eq_zero
    intro u _
    let z:=boundedLiftVector R u
    let route:=canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ))
    by_cases hh:registeredCellHit (nativeCenteredParent (m:=M.val) step.L mid) z q.1.1
    · have hl:¬route.length≤R:=hno u hh
      simp [z,route,mid,r,e,px,hh,hl,actualFirstMfPhysicalPath,actualPrescribedGaugePathCoefficient]
    · simp [z,mid,px,hh]
  obtain ⟨u,hHit,hLength⟩:=hterm
  let z:=boundedLiftVector R u
  let route:=canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ))
  have he:=actualFirstRegisteredMixedRouteEndpoint432 N M step.L step.hL hNM cutF cutN p.1.1 q.1.1 z hHit
  have hr:=actualFirstSignedPhysicalParentPathRadius432 step.L cutF cutN hNM h p.1.1 route
  rw [he,actualFirstSignedCompoundRootParent432 N M step.L step.hL hNM cutN cutOut h] at hr
  exact hr.trans (by exact_mod_cast hLength)

theorem actualFirstRegisteredMnOwnerRadius432(b:BC RB)(q:CC C)
    (hne:X.M (.inr b) q≠0):dist (AnchorB b.1) (AnchorC q.1)≤((R/(2*step.L):ℕ):ℝ):=by
  classical
  let T:=R/(2*step.L)
  have hterm:∃u:Fin 4→Fin(2*T+1),
      let p:=canonicalRoute (boundedLiftVector T u)
      p.length≤T∧endSigned b.1.1 p=q.1.1:=by
    by_contra! hno
    apply hne
    change registeredMn actualHardTwoPoleSplit step (actualFirstSoftRowConstants hc sc) W T b q=0
    unfold registeredMn actualCanonicalGaugeCoefficient
    apply Finset.sum_eq_zero
    intro u _
    simp [hno u]
  obtain ⟨u,hl,he⟩:=hterm
  have hd:=actualFirstNativeCoarseSignedPathRadius432 M b.1.1 (canonicalRoute (boundedLiftVector T u))
  rw [he] at hd
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432 cutOut h,actualOldSignedNativeCoordRead432 cutOut h]
  change (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (actualOldNativeSignedCoord432 h (toNativeSite b.1.1))
    (actualOldNativeSignedCoord432 h (toNativeSite q.1.1)):ℝ)≤_
  rw [actualOldNativeSignedDistEq432]
  exact hd.trans (by exact_mod_cast hl)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredMfOwnerRadius432
