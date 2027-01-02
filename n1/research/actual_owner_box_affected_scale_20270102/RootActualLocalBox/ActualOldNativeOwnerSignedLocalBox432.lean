import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeFailedSiteOwnerLocalEligibility432
import ActualOldNativeCoarseBoxActualFrameAt432
import ActualOldNativeSignedPhysicalBoxDistance432
import ActualOldNativeSignedPhysicalBoxChord432
import OriginalActualAffectedCoarseBoxPrice851
import ActualOldNativeSignedParentMetric432
import ActualOldNativeWeakCutSupport432
import OriginalActualCompleteFineReserve851
import OriginalActualNativeSelectorCut851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851 XuGap.ActualNativeSelectorCut851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102FineClosure : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102FineClosure : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102FineClosure : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102FineClosure : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootSeedGeoActUnique20270102FineClosure : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (y:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "Uheld"=>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z


local notation "Qheld"=>rawPredictor432 G Uheld a β hδQ
local notation "X"=>registeredOrdinaryInput S step row v Uheld Ubar V Qheld cut

local notation "D"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut Uheld
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)
local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun h b=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)
local notation "selected"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites0 r tag
local notation "current"=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
local notation "mean"=>actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
variable (sg:ℂ)
local notation "DeTy"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z

/-! The actual selected held owner factor, same literal seed sites
and signed physical face corner. A nearby strong original row must
be a chosen fine seed in the same actual 20r inner component,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Uheld


local notation "kk"=>fun K:ℕ=>4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹

theorem actualOldNativeOwnerSignedLocalBox432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (A:ActualInnerComponent sites0 r)(o:originalFullSeedComponent851 sites0 r)(hr:1≤r)
    (hAo:A∈actualInnerOwnersOfFull sites0 r o)(x:NativeSite M.val)(hx:actualInnerMask sites0 r A x=true)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (p Kbox:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T idH).lift i)
    (hp:0<p)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)(hR:((Kbox+2:ℕ):ℝ)≤r)
    (hJ:0<step.J)(hδQ0:0<δQ)(hδQ1:δQ<1)(hm:1<M.val)(hCn:0≤Cn)
    (hMem:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T idH).member d)
    (hδ:0<δ)(ht:0<v.t)(hχ:∀u,4≤u→χ u=0)(hSmall:96*(p:ℝ)^10*(2*(δ*v.t))<δF)
    (h:H)(q:RegisteredFace M.val)(hq:dist (coarse h q) x≤r):
    chord ((Xh h).coarseGroup q)≤
      fineBoxValue (Xh h) (actualOldNativeSignedFineBox432 step.L (Kbox+2) h) (kk Kbox) (q,0)+
      noiseBoxValue (Xh h) (actualOldNativeSignedNoiseBox432 h) (q,0):=by
  classical
  let q0:=actualOldNativeAffineRegisteredFaceEquiv432 h q
  have hd:dist (coarse h q) (toNativeSite q0.1)≤2:=actualOldNativeSignedCoarseCornerDist432 h q
  have hElig:∀i:Fin 4,let yy:=actualOldNativeCoarseBoundaryVertex432 q0 i
      ¬rawSiteOK432 G Uheld yy → rawSiteEligible432 G Uheld yy (a yy):=by
    intro i yy hFail
    have hd1:dist (toNativeSite q0.1) (toNativeSite yy)≤2:=by
      change (nativeSupDist (toNativeSite q0.1) (toNativeSite yy):ℝ)≤2
      exact_mod_cast actualOldNativeCoarseVertexNear432 q0 i
    have hd2:dist (toNativeSite yy) x≤297*r:=by
      linarith [dist_triangle (toNativeSite yy) (toNativeSite q0.1) (coarse h q),dist_triangle (toNativeSite yy) (coarse h q) x,
        dist_comm (toNativeSite yy) (toNativeSite q0.1),dist_comm (toNativeSite q0.1) (coarse h q)]
    exact actualOldNativeFailedSiteOwnerLocalEligibility432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites A o hr hAo x hx hB p Kbox eP hLift hp (by omega) (by omega) hR hδ ht hχ hSmall yy hd2 hFail
  have hbox:=actualOldNativeCoarseBoxActualFrameAt432 (hNM:=hNM) (T idH)
    axialDecode member decode δF δQ Cn S row v Uheld Ubar V cut a β hδQ1 p Kbox eP hLift
    hp hJ hδQ0 hm hCn hLarge hSize hMem q0 hElig
  exact actualOldNativeSignedBoxChordBound432 step.L (Kbox+2) (kk Kbox) h
    Uheld V Qheld q hbox
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerSignedLocalBox432
