import ActualOldNativeOwnerLocalEq106Reads432
import ActualOldNativeCanonicalHeldLocalRelativeCopy432
import ActualOldNativeFrozenPlateauComponentPrice432
import ActualOldNativeHeldFrozenPlateauLocalArc432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualSelectedEnergyRoster851 XuGap.ActualInnerUnionReserve851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102Eq106ArcLocalV3 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102Eq106ArcLocalV3 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102Eq106ArcLocalV3 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102Eq106ArcLocalV3 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootSeedGeoActUnique20270102Eq106ArcLocalV3 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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
be a chosen fine seed and force the H200 point into the actual inner union,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Uheld

/-- Actual one-owner local held reconstruction. Strong nearby rows
force the same H200 point into its actual inner union; outside it,
the exact Eq10.6 tree estimate and actual held coordinate price
give one local inserted field equal to the genuine held completion
on the full supplied physical read roster. -/
theorem actualOldNativeOwnerLocalHeldPlateauArc432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hcchart:0<cchart)
    (hχ:∀s:ℝ,4≤s→χ s=0)
    (hOwner:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (x:NativeSite M.val)(hx:nativeFullH200Mask sites0 r o x=true)
    (hOuter:actualInnerUnionMask sites0 r o x=false)
    (E:Finset (Link N.val))(B:ℝ)(K:ℕ)
    (hE:∀e∈E,dist x (nativeCenteredParent (m:=M.val) step.L e.1)≤B)
    (hBudget:B+(((2*step.L+2*K+2+2)/step.L+1:ℕ):ℝ)≤2*r)
    (hK:4*step.L≤K)(hL:2≤step.L)(hM:1<M.val)
    (hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hsmall:3*(K:ℝ)*(6*v.t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<1)
    (hpass:3*(K:ℝ)*(6*v.t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<δF)
    (hLift:∀i:I,(canonicalRoute ((T idH).lift i)).length≤K)
    (hPLen:∀i j oo,(actualOrderedLiftRoute oo ((T idH).lift j-(T idH).lift i)).length≤K)
    (hRLen:∀i oo,(actualOrderedLiftRoute oo ((T idH).lift i)).length≤K)
    (hd:dchart≤1)(hf:0<cfrozen)
    (hChart:actualOldNativeRelativeCopyConstant432 step.L K (2*Wth)*v.t<dchart)
    (hscale:(Real.pi/2)*actualOldNativeRelativeCopyConstant432 step.L K (2*Wth)≤cfrozen)
    (hFrozen:∀s:ℝ,0≤s→s≤1→χfrozen s=1):
    let ins:ActualFrameInput N.val:=fun q=>actualHeldCoordinate Win A0 (Real.sqrt y)⁻¹ z q+
      actualOldNativeCanonicalFrozenVec432 step.L sites0 r tree V UF dchart cfrozen v.t χfrozen q
    let wloc:=actualOldNativeMarkReadRestriction432 E ins
    ‖wloc‖≤(2*cchart+cfrozen)*v.t ∧ ∀e∈E,
      actualOldPhysicalInsertedField432 Ubar wloc e=Uheld e:=by
  classical
  intro ins wloc
  let Crel:=actualOldNativeRelativeCopyConstant432 step.L K (2*Wth)
  have hh:=actualOldNativeOwnerLocalEq106Reads432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport βc hSites o hr hδ ht hδsmall hW hcchart hχ hOwner x hx hOuter E B
    (2*step.L+2*K+2) hE hBudget
  have hRel(e:Link N.val)(he:e∈E):chord (Uheld e*(Ubar e)⁻¹)≤Crel*v.t:=by
    exact actualOldNativeCanonicalHeldLocalRelativeCopy432 (hNM:=hNM)
      (T idH) axialDecode member decode δF δQ Cn hδQ tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z
      Uheld rfl a β e K v.t (2*Wth) ht.le (by positivity) hK hL hM hPeriod hsmall hpass
      hLift hPLen hRLen (hh.1 e he) (fun _=>hh.2.1 e he)
  have hFrozenRel(e:Link N.val)(he:e∈E)(hfr:actualFrozenLink sites0 step.L r tree e=true):
      chord (UF e*(Ubar e)⁻¹)≤Crel*v.t:=
    actualOldNativeCanonicalFrozenRelativeCopyFromHeld432 tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z
      Uheld rfl e Crel v.t hfr (hRel e he)
  have hLoc(e:Link N.val)(he:e∈E)(c:Fin 3):|ins (e,c)|≤(2*cchart+cfrozen)*v.t:=by
    have hA:=hh.2.2 e he c
    have hF:|actualOldNativeCanonicalFrozenVec432 step.L sites0 r tree V UF dchart cfrozen v.t χfrozen (e,c)|≤cfrozen*v.t:=by
      by_cases hfr:actualFrozenLink sites0 step.L r tree e=true
      · have hrel:=hFrozenRel e he hfr
        have hch:chord (UF e*(Ubar e)⁻¹)<dchart:=hrel.trans_lt hChart
        have hs:(Real.pi/2)*chord (UF e*(Ubar e)⁻¹)≤cfrozen*v.t:=calc
          _≤(Real.pi/2)*(Crel*v.t):=mul_le_mul_of_nonneg_left hrel (by positivity)
          _=((Real.pi/2)*Crel)*v.t:=by ring
          _≤_:=mul_le_mul_of_nonneg_right hscale ht.le
        simpa only [actualOldNativeCanonicalFrozenVec432,if_pos hfr,actualOldNativeFrozenRawLogVec432]
          using actualOldNativeFrozenPlateauComponentPrice432 (UF e*(Ubar e)⁻¹)
            dchart cfrozen v.t χfrozen hd (mul_pos hf ht) hch hs hFrozen c
      · simp [actualOldNativeCanonicalFrozenVec432,hfr]
        exact mul_nonneg hf.le ht.le
    exact (abs_add_le _ _).trans ((add_le_add hA hF).trans_eq (by ring))
  exact actualOldNativeCanonicalHeldFrozenPlateauLocalArc432 step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z
    dchart cfrozen v.t Crel χfrozen hd ht hf hChart hscale hFrozen E ((2*cchart+cfrozen)*v.t)
    (by positivity) hFrozenRel hLoc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLocalHeldPlateauArc432
