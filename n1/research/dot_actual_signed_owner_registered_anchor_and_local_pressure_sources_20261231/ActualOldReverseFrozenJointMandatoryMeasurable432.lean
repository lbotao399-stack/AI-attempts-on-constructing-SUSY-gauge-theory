import ActualOldReverseFrozenJointAffineMeasurable432
import ActualOldReverseLocalOwnerScalarMeasurable432
import ActualOldReverseHeldTaggedMandatoryMeasurable432

/-! Direct same actual old original joint mandatory values\non frozen Haar × Used, with same genuine copied row bank,\nGram fixed across frozen, mean and actual raw U/Q moving.\nLiteral per-frozen source, no independent finite chart. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeCurvatureChord851 ActualRepairReferenceMeasurable851
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851 ActualNativeFaceSelectorBall851
  ActualSelectedGramWindowBinding851 ActualPredictorTrueMean851
open MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section

variable {N M:ℕ+}{Seed:Type*}[Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "H"=>ActualFirstSignedChannel432

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)(hχ:Measurable χfrozen)
local notation "w" => actualOldOrdinaryNativeWindows432 N M step.L sites r tree

local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (Used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Z" => Config N.val×(Used→ℝ)
local notation "Rows0" => fun p:Z=>actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC
  hnz cut sites r tree p.1 dchart cfrozen χfrozen
local notation "Held" => fun p:Z=>actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  (Rows0 p) Used p.1 unused y hy cutF


local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "R" => ActualOldAllChannelInputRow432 N M


open ActualOldReverseRawTaggedPredictor432 ActualGeneratedComponentIntegrated851
  ActualGeneratedMandatorySplit851 ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box"=>Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable (hUnique:∀(u:Site M.val)(U:Config N.val),rawSiteOK432 G U u→∀f:I→SU2,
      (U,f)∈rawMinRelation432 G u→f=rawRootedMin432 G U u)
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix Col Col ℝ)
variable (χ rho:ℝ→ℝ)(hχPr:Measurable χ)(hρ:Measurable rho)
variable (δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
variable (covered:Site N.val→Bool)(bad:Z→Site N.val→Bool)
variable (active:Link N.val→Bool)(hbad:∀x,MeasurableSet {p:Z|bad p x=true})

local notation "X" => fun p h=>actualOldReverseHeldTaggedMovingInput432 G (Held p) a b hδ
    steps step row v V cutC cut p.2 h

/-- Use the original per-frozen actual Val constructor, then
evaluate its own actual Used coordinate. The per-frozen bad callback
is precisely restriction of the genuine joint Boolean predicate. -/
def actualOldFrozenJointOwnerValues432:
    ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=H)(De:=Link N.val)
      (Tag:=ActualOldReverseLikelihoodKey432 M.val)
      (Pr:=ActualOldOwnerProfileKey432 F B N.val):=
  let V0:=fun p:Z=>actualOldReverseHeldWeightedOwnerValues432 (Held p)
    (actualOldReverseHeldTaggedMovingInput432 G (Held p) a b hδ steps step row v V cutC cut)
    j0 β Aflat step.L r χ rho δ W cchart Sf Sn covered (fun z=>bad (p.1,z)) active
    (actualOldReverseHeldPhysicalLinkRadius432 (Held p)) step.J
    (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
    (fun (_:Unit)=>rawBondOK432 G) G.decode (fun _=>()) a b
  {rows:=fun p=>(V0 p).rows p.2,
    cur:=fun p=>(V0 p).cur p.2,mean:=fun p=>(V0 p).mean p.2,
    sg:=fun p=>(V0 p).sg p.2,detLog:=fun p=>(V0 p).detLog p.2,
    likelihood:=fun p=>(V0 p).likelihood p.2,profile:=fun p=>(V0 p).profile p.2}

local notation "Val"=>actualOldFrozenJointOwnerValues432 T steps row v cutC hnz cut sites r tree
  dchart cfrozen χfrozen Used unused y hy axialDecode member decode δF δQ Cn hδ a b
  j0 β Aflat χ rho δ W cchart Sf Sn covered bad active

variable (Geo:ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=Seed)
    (F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)(H:=H)
    (Fr:=Link N.val)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)
    (Pr:=ActualOldOwnerProfileKey432 F B N.val))

include hχ hUnique hχPr hρ hbad in
theorem actualOldFrozenJointMandatoryValueMeasurable432
    (l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=Link N.val)
      (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=ActualOldOwnerProfileKey432 F B N.val)
      Geo.selected):
    Measurable (actualMandatoryValue Geo Val β l):=by
  let U0:=fun h p=>actualOldOrdinarySignedNativeField432 N cutF ((Held p).rawNative p.2) h
  let Ub:=fun h (_:Z)=>actualOldOrdinarySignedNativeField432 N cutF
    (actualOldOrdinaryCopiedField432 N step.L V) h
  let V0:=fun h (_:Z)=>actualOldOrdinarySignedNativeField432 M cutC V h
  let Q0:=fun h p=>actualOldOrdinarySignedNativeField432 M cutC
    (actualOldReverseHeldRawQ432 G (Held p) a b hδ p.2) h
  have hu:∀h,Measurable (U0 h):=fun h=>
    (actualOldSignedNativeFieldContinuous432 N cutF h).measurable.comp
      (actualOldReverseFrozenHeldRawNativeMeasurable432 T steps row v cutC hnz cut sites r tree
        dchart cfrozen χfrozen hχ Used unused y hy)
  have hb:∀h,Measurable (Ub h):=fun _=>measurable_const
  have hv:∀h,Measurable (V0 h):=fun _=>measurable_const
  have hq:∀h,Measurable (Q0 h):=fun h=>
    (actualOldSignedNativeFieldContinuous432 M cutC h).measurable.comp
      (actualOldReverseFrozenHeldRawQMeasurable432 T steps row v cutC hnz cut sites r tree
        dchart cfrozen χfrozen hχ Used unused y hy axialDecode member decode δF δQ Cn hδ a b hUnique)
  let S:=actualOldDiagonalHistory432 steps
  let h0:=actualFirstIdentityChannel432
  have hF:∀p:F,Measurable (fun z:Z=>chord ((X z h0).fineGroup p)):=
    actualOldRegisteredFineChordMeasurable432 S step row v (U0 h0) (Ub h0) (V0 h0) (Q0 h0) cut (hu h0)
  have hN:∀p:B,Measurable (fun z:Z=>chord ((X z h0).noiseGroup p)):=
    actualOldRegisteredNoiseChordMeasurable432 S step row v (U0 h0) (Ub h0) (V0 h0) (Q0 h0) cut (hv h0) (hq h0)
  exact actualOldOriginalMandatoryValueMeasurable432 Geo Val
    (fun h=>actualOldRegisteredFineEnergyMeasurable432 S step row v (U0 h) (Ub h) (V0 h) (Q0 h) cut (hu h) (hb h) (hv h))
    (fun h=>actualOldRegisteredNoiseEnergyMeasurable432 S step row v (U0 h) (Ub h) (V0 h) (Q0 h) cut (hb h) (hv h) (hq h))
    (fun h=>actualOldRegisteredCoarseEnergyMeasurable432 S step row v (U0 h) (Ub h) (V0 h) (Q0 h) cut (hv h))
    (fun h=>actualOldRegisteredMismatchEnergyMeasurable432 S step row v (U0 h) (Ub h) (V0 h) (Q0 h) cut (hu h) (hb h) (hv h) (hq h))
    (fun h=>actualOldRegisteredComplementEnergyMeasurable432 S step row v (U0 h) (Ub h) (V0 h) (Q0 h) cut (hv h))
    (fun h=>actualOldRegisteredDefectEnergyMeasurable432 S step row v (U0 h) (Ub h) (V0 h) (Q0 h) cut (hb h) (hv h))
    (actualOldFrozenHeldJointAffineCurrentMeasurable432 T steps row v cutC hnz cut sites r tree dchart cfrozen χfrozen hχ Used unused y hy)
    (actualOldFrozenHeldJointAffineMeanMeasurable432 T steps row v cutC hnz cut sites r tree dchart cfrozen χfrozen hχ Used unused y hy)
    (fun _=>measurable_const)
    (actualOldReverseFrozenHeldRawLikelihoodMeasurable432 T steps row v cutC hnz cut sites r tree dchart cfrozen χfrozen hχ
      Used unused y hy axialDecode member decode δF δQ Cn a b hUnique)
    (actualOldOwnerProfileMeasurable432 (fun p=>X p h0) v.t (fun _=>rfl)
      χ rho hχPr hρ δ W cchart Sf Sn covered bad active
      (fun p=>actualOldReverseHeldPhysicalLinkRadius432 (Held p) p.2)
      (actualOldFrozenHeldJointRadiusMeasurable432 T steps row v cutC hnz cut sites r tree dchart cfrozen χfrozen hχ Used unused y hy)
      hF hN hbad) β l

theorem actualOldFrozenJointFrozenValueMeasurable432(l:Link N.val):
    Measurable (actualFrozenValue Val l):=measurable_const

end
end Step17Source.Occupied.Marked
