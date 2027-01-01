import ActualOldNativeSignedCarryGoodFromClearance432
import ActualOldNativeGoodCarryCandidateReach432
import ActualOldNativeAffineSignedCenteredParent432
import ActualPaperSelectedFineSeedClearance432
import ActualOldNativeSelectedNoiseSeedClearance432
/-! Actual selected original fine/noise carry candidates have both
literal good direct chord and complete relaxed coarse mask. The
same true generated seed/Bad roster, actual signed face geometry,
and actual before-field lift hit/cut are used. Only explicit original
scale clearance inequalities remain. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(V Q:Config M.val)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites X step.L id Sf Sn Bad
variable (r:ℝ)(tree:Link N.val→Bool)
variable (hNM:N.val=step.L*M.val)

private theorem actualOldNativePhysicalParentRead432(L:ℕ)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val):
    toNativeSite (physicalParent (m:=M.val) L x)=nativeCenteredParent (m:=M.val) L x:=by
  funext j
  exact fromNativeSiteCoord _ j

include hNM in
theorem actualOldNativeSelectedFineCarryCandidateGood432(hOdd:step.L%2=1)
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (h:H)(f:FC (RegisteredFace N.val))(c:CC (RegisteredFace M.val))
    (hsel:actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut h f.1=true)
    (hc:c∈actualOldNativeGoodCarryCandidates432 step cut
        (.inl f:InputRow (RegisteredFace N.val) (RegisteredBond M.val)))
    (Rg:ℝ)(hRg:0≤Rg)(ht:0<v.tc)(hr:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Rg)
    (hbudget:((cut/step.L+1:ℕ):ℝ)+Rg+2≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2)
    (Us Ubs:Config N.val)(Qs:Config M.val):
    let Xh:=registeredOrdinaryInput S step row v Us Ubs
      (actualOldNativeAffineSignedField432 V h) Qs cut
    chord (Xh.coarseGroup c.1)≤Xh.tc ∧ Xh.eval.maskc c.1=true:=by
  let x:=physicalParent (m:=M.val) step.L f.1.1
  have hx:toNativeSite x=nativeCenteredParent step.L f.1.1:=
    actualOldNativePhysicalParentRead432 step.L f.1.1
  have hx':toNativeSite (actualOldNativeAffineSignedSite432 h x)=
    nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1.1):=by
    dsimp [x]
    rw [←actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM h f.1.1,
      actualOldNativePhysicalParentRead432]
  have hdist:dist (toNativeSite x) (toNativeSite c.1.1)≤((cut/step.L+1:ℕ):ℝ):=by
    rw [hx]
    change (nativeSupDist _ _:ℝ)≤_
    exact_mod_cast actualOldNativeGoodCarryCandidateFineReach432 step cut f c hc
  have hFar:∀s:actualChosenSeeds Sf Sn Bad,∀y∈sites s,
    ((cut/step.L+1:ℕ):ℝ)+Rg+2<dist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) y:=by
    intro s y hy
    rw [hx']
    exact hbudget.trans_lt (actualPaperSelectedFineAnchorFar432 (hNM:=hNM) sites r tree cut h f.1 hsel s y hy)
  exact actualOldNativeSignedCarryGoodFromClearance432 S step row v U Ubar V Q cut Sf Sn Bad hBad
    h x ((cut/step.L+1:ℕ):ℝ) Rg hRg ht hr hdelay hFar c.1 hdist Us Ubs Qs

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))

theorem actualOldNativeSelectedNoiseCarryCandidateGood432
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (P:ℕ)(hLift:∀h i j,|(T h).lift i j|≤(P:ℤ))
    (h:H)(q:BC (RegisteredBond M.val))(c:CC (RegisteredFace M.val))
    (hsel:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h q.1=true)
    (hc:c∈actualOldNativeGoodCarryCandidates432 step cut
        (.inr q:InputRow (RegisteredFace N.val) (RegisteredBond M.val)))
    (Rg:ℝ)(hRg:0≤Rg)(ht:0<v.tc)(hr:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Rg)
    (hbudget:((cut/step.L:ℕ):ℝ)+Rg+2≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (Us Ubs:Config N.val)(Qs:Config M.val):
    let Xh:=registeredOrdinaryInput S step row v Us Ubs
      (actualOldNativeAffineSignedField432 V h) Qs cut
    chord (Xh.coarseGroup c.1)≤Xh.tc ∧ Xh.eval.maskc c.1=true:=by
  have hdist:dist (toNativeSite q.1.1) (toNativeSite c.1.1)≤((cut/step.L:ℕ):ℝ):=by
    change (nativeSupDist _ _:ℝ)≤_
    exact_mod_cast actualOldNativeGoodCarryCandidateNoiseReach432 (N:=N) step cut q c hc
  have hFar:∀s:actualChosenSeeds Sf Sn Bad,∀y∈sites s,
    ((cut/step.L:ℕ):ℝ)+Rg+2<dist (toNativeSite (actualOldNativeAffineSignedSite432 h q.1.1)) y:=by
    intro s y hy
    exact hbudget.trans_lt (actualOldNativeSelectedNoiseAnchorFar432 (hNM:=hNM) sites r tree T V P hLift h q.1 hsel s y hy)
  exact actualOldNativeSignedCarryGoodFromClearance432 S step row v U Ubar V Q cut Sf Sn Bad hBad
    h q.1.1 ((cut/step.L:ℕ):ℝ) Rg hRg ht hr hdelay hFar c.1 hdist Us Ubs Qs

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFineCarryCandidateGood432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseCarryCandidateGood432
