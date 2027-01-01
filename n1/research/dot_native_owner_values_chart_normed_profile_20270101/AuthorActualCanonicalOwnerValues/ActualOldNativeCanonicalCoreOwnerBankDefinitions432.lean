import ActualOldNativeCanonicalCoreOwnerGeometry432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualGeneratedOwnerModulus851
open scoped BigOperators Matrix
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34_4915dffc : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34_4915dffc : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34_4915dffc : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34_4915dffc : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
variable {Seed:Type}[Fintype Seed]
variable (sites0:Seed→Finset (NativeSite M.val))(tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b1OwnerHeldAct34_4915dffc : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree
variable (y:ℝ)
variable (z:Act→ℝ)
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
local notation "De"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z


/-! Exact actual canonical held G/V bank under the original Used
completion. Existing B1 physical definitions, anchors, raw predictor,
determinant/profile and held rows unchanged. Core owner factor equality
will be literal installed owner equality once duplicated U13 declarations
are rebound to actual original core. Source-only coimport candidate,
not native receipt. -/

def actualOldNativeCanonicalCoreFullValues432:
    ActualOwnerValues (Z:=Act→ℝ)
      (F:=RegisteredFace N.val) (B:=RegisteredBond M.val) (C:=RegisteredFace M.val) (K:=RegisteredComplement M.val)
      (A:=XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val))
      («H»:=H) («De»:=De) (Tag:=ActualOldNativeReverseLikelihoodKey432 M.val)
      (Pr:=ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val):=
  ⟨fun z0:Act→ℝ=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut
      (actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z0),
    fun z0:Act→ℝ=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z0,
    fun (_:Act→ℝ)=>mean,fun (_:Act→ℝ)=>sg,fun (_:Act→ℝ)=>detLog,
    fun z0:Act→ℝ=>actualOldNativeRawReverseLikelihoodKey432 G
      (actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z0) a β,
    fun z0:Act→ℝ=>
      let U:=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z0
      let Q:=rawPredictor432 G U a β hδQ
      actualOldNativeOwnerProfileValue432 (registeredOrdinaryInput S step row v U Ubar V Q cut)
       χ rho δ Wth cchart Sf Sn covered (actualOldNativeFineBad432 U v.t) active
       (actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z0)⟩

def actualOldNativeCanonicalCoreValuesPullback432 {Z Z' F0 B0 C0 K0 A1 H1 De1 Tag1 Pr1:Type}
    (V0:ActualOwnerValues (Z:=Z) (F:=F0) (B:=B0) (C:=C0) (K:=K0) (A:=A1)
      («H»:=H1) («De»:=De1) (Tag:=Tag1) (Pr:=Pr1)) (f:Z'→Z):
    ActualOwnerValues (Z:=Z') (F:=F0) (B:=B0) (C:=C0) (K:=K0) (A:=A1)
      («H»:=H1) («De»:=De1) (Tag:=Tag1) (Pr:=Pr1):=
  ⟨V0.rows∘f,V0.cur∘f,V0.mean∘f,V0.sg∘f,V0.detLog∘f,V0.likelihood∘f,V0.profile∘f⟩

def actualOldNativeCanonicalCoreValues432
    (used:Finset (ActualOldOrdinaryActiveCol432 N M step.L sites0 r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)))
    (unused:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ):
    ActualOwnerValues (Z:=used→ℝ)
      (F:=RegisteredFace N.val) (B:=RegisteredBond M.val) (C:=RegisteredFace M.val) (K:=RegisteredComplement M.val)
      (A:=XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val))
      («H»:=H) («De»:=De) (Tag:=ActualOldNativeReverseLikelihoodKey432 M.val)
      (Pr:=ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val):=
  actualOldNativeCanonicalCoreValuesPullback432
    (actualOldNativeCanonicalCoreFullValues432 (hNM:=hNM) (T:=T) (V:=V) (axialDecode:=axialDecode) (member:=member) (decode:=decode) (δF:=δF) (δQ:=δQ) (Cn:=Cn) (a:=a) (β:=β) (hδQ:=hδQ) (steps:=steps) (row:=row) (v:=v) (cut:=cut) (Sf:=Sf) (Sn:=Sn) (sites0:=sites0) (tag:=tag) (r:=r) (UF:=UF) (dchart:=dchart) (cfrozen:=cfrozen) (χfrozen:=χfrozen) (y:=y) (sg:=sg) (χ:=χ) (rho:=rho) (δ:=δ) (Wth:=Wth) (cchart:=cchart) (selectedK:=selectedK) (Xsupport:=Xsupport))
    (fun u:used→ℝ=>actualHeldCompletion used u unused)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCoreFullValues432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCoreValuesPullback432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCoreValues432
