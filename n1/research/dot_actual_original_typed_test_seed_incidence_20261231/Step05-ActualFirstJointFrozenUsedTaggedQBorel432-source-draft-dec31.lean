import Step05ActualFirstJointHeldChartMeasurable432
import Step05ActualFirstHeldRawTaggedQBorel432

/-! Joint actual first raw tagged Q/H1 under frozen-Haar and Used,
same true first measured fixed geometry and literal MID projection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualChosenSeedSector851
open MeasureTheory
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {P:Type}[Fintype P][Nonempty P][DecidableEq P]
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

include hUF hχ hUnique in
theorem actualFirstJointFrozenUsedRawQMeasurable432:
    Measurable (fun x:JZ=>actualFirstRawTaggedNoise432 N M step.L step.J cutN RawT step.hL hNM
      axialDecode member decode δF δQ Cn ((U x.1).rawFine x.2) a b hδ):=
  (rawPredictorMeasurable432 RG hUnique a b hδ).comp
    (actualFirstJointFrozenUsedMIDMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy)

include hUF hχ hUnique in
theorem actualFirstJointFrozenUsedH1Measurable432(l:ActualReferenceTag M):
    Measurable (fun x:JZ=>actualFirstHeldRawTaggedLikelihood432 (U x.1) step.L step.J cutN
      RawT step.hL hNM axialDecode member decode δF δQ Cn a b x.2 l):=by
  have hm:=actualFirstJointFrozenUsedMIDMeasurable432 step hNM cutF cutN cutOut W T hUnit
    hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy
  cases l with
  | tree y=>exact measurable_const
  | frame y=>exact (rawReverseLikelihoodMeasurable432 RG hUnique a b (y,none)).comp hm
  | connector y i=>exact (rawReverseLikelihoodMeasurable432 RG hUnique a b (y,some i)).comp hm

end Step17Source.Occupied.Marked
