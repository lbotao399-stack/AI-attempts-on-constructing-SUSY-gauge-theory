import Step05ActualFirstJointFrozenUsedPrMeasurable432
import ActualOldOriginalMandatoryValueMeasurable432
import ActualOldOwnerHaarDeficit432

/-! Joint first actual mandatory Borel values. Same original UF and
used coordinates, actual raw energy/Q/H1 and Pr, moving affine f
and mean, original measured paired determinant fixed via same L/w,
real s_g. No additional conditional density or probability. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualChosenSeedSector851
open MeasureTheory
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {P KL:Type}[Fintype P][Nonempty P][DecidableEq P]
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (W:Paper.GaugeField M)
local notation "UC" => actualFirstOriginalCopiedPaper432 step cutF cutN cutOut W
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=P) step hNM cutN (cutN+1) UC)
variable (hUnit:∀b:B,∃u:Paper.SU2,u.val=
    actualFirstMeasuredReferencePredictorMatrix432 N M T actualFirstIdentityChannel432 b)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
  (R radius:ℕ)
local notation "XC" => actualFirstSignedCopiedInput432 N M hard soft step v cutF cutN cutOut
  (cutN+1) (cutOut+1) UC W (actualFirstMeasuredPhysicalPredictor432 N M cutOut T hUnit) R
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M step.L cutF cutN XC
  actualFirstIdentityChannel432 id Sf Sn Bad
variable (r:ℝ)(tree:FineLink N→Bool)
local notation "Active" => ActiveCol N M step.L Sites cutN r tree
variable {Z:Type}[MeasurableSpace Z](UF:Z→Config (N*2).val)(hUF:Measurable UF)(aCap:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)
local notation "Copy" => actualFirstCompoundNativeCopy432 step.L cutF cutN (sourceConfig M cutOut W)
local notation "FrozenVec" => fun z=>actualFirstFrozenPhysicalVector432 N cutF (UF z) Copy aCap χ



variable (used:Finset Active)(unused:Active→ℝ)(y:ℝ)(hy:0<y)
local notation "U" => fun z:Z=>actualFirstMeasuredHeldChartFrozenSameSource432
  step hNM cutF cutN cutOut W T hUnit hard soft v R radius Sf Sn Bad r tree (UF z) aCap χ used unused y hy
local notation "JZ" => Z×(used→ℝ)
local notation "Win" => actualFirstNativeWindows432 cutF (compoundWindows N M step.L Sites cutN r tree radius)
local notation "RowsZ" => fun x:JZ=>actualFirstNativeRows432 cutF
  (actualFirstMeasuredFrozenRows432 step hNM cutF cutN cutOut W T hUnit hard soft v R Sf Sn Bad r tree UF aCap χ x.1)



variable (RawT:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=P))
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
local notation "RG" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J RawT step.hL hNM
  axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 RG U y→∀f:P→SU2,
  (U,f)∈rawMinRelation432 RG y→f=rawRootedMin432 RG U y)


local notation "RawX" => fun x (h:H)=>actualFirstHeldRawTaggedInput432 (U x.1) step.L step.J cutN cutOut RawT
  step.hL hNM axialDecode member decode δF δQ Cn hard soft step v (sourceConfig M cutOut W) a b hδ R x.2 h


variable (regular:Finset(Link(N*2).val))(j0:ℝ)
variable (selectedK:Finset KL)(originalSupport:KL→Finset(NativeSite (N*2).val))
variable (δ W0:ℝ)(chart haarExtension:Link(N*2).val→(Fin 3→ℝ)→ℝ)
variable (hc:∀e,Measurable (chart e))(ho:∀e,Measurable (haarExtension e))


local notation "D0" => fun z=>actualFirstMeasuredHeldDeterminantFrozenSameSource432 step hNM cutF cutN cutOut W T hUnit
  hard soft v R radius Sf Sn Bad r tree (UF z) aCap χ (used→ℝ)
local notation "Val" => fun z=>actualFirstHeldMandatoryPhysicalPrValues432 (U z) step.L step.J cutN cutOut RawT
  step.hL hNM axialDecode member decode δF δQ Cn hard soft step v (sourceConfig M cutOut W)
  a b hδ R (D0 z) (XuGap.actualOldOwnerChartSg432 j0 (Real.sqrt y)⁻¹)
  regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension

def actualFirstJointFrozenUsedMandatoryValues432:
    ActualOwnerValues (Z:=JZ)(F:=F)(B:=B)(C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M)
      (A:=InputRow F B)(H:=H)(De:=FineLink N)(Tag:=ActualReferenceTag M)
      (Pr:=ActualFirstOriginalPhysicalPr432 N F B regular) where
  rows x:= (Val x.1).rows x.2
  cur x:= (Val x.1).cur x.2
  mean x:= (Val x.1).mean x.2
  sg x:= (Val x.1).sg x.2
  detLog x:= (Val x.1).detLog x.2
  likelihood x:= (Val x.1).likelihood x.2
  profile x:= (Val x.1).profile x.2

local notation "JV" => actualFirstJointFrozenUsedMandatoryValues432 step hNM cutF cutN cutOut W T hUnit
  hard soft v R radius Sf Sn Bad r tree UF aCap χ used unused y hy RawT axialDecode member decode
  δF δQ Cn hδ a b regular j0 selectedK originalSupport δ W0 chart haarExtension

variable {Y GeoSeed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype GeoSeed]
variable (Geo:ActualOwnerGeometry (Y:=Y)(Seed:=GeoSeed)(F:=F)(B:=B)
  (C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M)
  (A:=InputRow F B)(H:=H)(Fr:=FineLink N)(De:=FineLink N)
  (Tag:=ActualReferenceTag M)(Pr:=ActualFirstOriginalPhysicalPr432 N F B regular))

include hUF hχ hUnique hc ho in
theorem actualFirstJointFrozenUsedMandatoryMeasurable432(β:ℂ)
    (l:PhysicalMandatory (F:=F)(B:=B)(C:=RegisteredFace M.val)(K0:=RegisteredFirstComplement N M)
      (De:=FineLink N)(Tag:=ActualReferenceTag M)(Pr:=ActualFirstOriginalPhysicalPr432 N F B regular)
      Geo.selected):
    Measurable (actualMandatoryValue Geo JV β l) := by
  have hs:=fun h=>actualFirstJointFrozenUsedRawSixChordsMeasurable432 step hNM cutF cutN cutOut W T hUnit
    hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy
    RawT axialDecode member decode δF δQ Cn hδ a b hUnique h
  exact XuGap.actualOldOriginalMandatoryValueMeasurable432 Geo JV
    (fun h=>(hs h).1) (fun h=>(hs h).2.1) (fun h=>(hs h).2.2.1)
    (fun h=>(hs h).2.2.2.1) (fun h=>(hs h).2.2.2.2.1) (fun h=>(hs h).2.2.2.2.2.1)
    (fun h p=>actualFirstJointHeldAffineCurrentMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy (h,p))
    (fun h p=>actualFirstJointHeldAffineMeanMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy (h,p))
    (fun _=>measurable_const)
    (actualFirstJointFrozenUsedH1Measurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy
      RawT axialDecode member decode δF δQ Cn a b hUnique)
    (actualFirstJointFrozenUsedPrMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy
      RawT axialDecode member decode δF δQ Cn hδ a b hUnique regular selectedK originalSupport
      δ W0 chart haarExtension hc ho) β l

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstJointFrozenUsedMandatoryMeasurable432
