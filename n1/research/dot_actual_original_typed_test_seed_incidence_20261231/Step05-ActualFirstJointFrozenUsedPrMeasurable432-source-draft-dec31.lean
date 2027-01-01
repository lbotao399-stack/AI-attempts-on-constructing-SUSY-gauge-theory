import Step05ActualFirstJointFrozenUsedSixChordsMeasurable432

/-! Same joint first literal Pr roster, actual moving raw fine/noise
and finite q flags, actual same active coordinates and moving μ. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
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


variable (regular:Finset(Link(N*2).val))
variable (selectedK:Finset KL)(originalSupport:KL→Finset(NativeSite (N*2).val))
variable (δ W0:ℝ)(chart haarExtension:Link(N*2).val→(Fin 3→ℝ)→ℝ)
variable (hc:∀e,Measurable (chart e))(ho:∀e,Measurable (haarExtension e))

include hUF hχ hUnique hc ho in
theorem actualFirstJointFrozenUsedPrMeasurable432(p:ActualFirstOriginalPhysicalPr432 N F B regular):
    Measurable (fun x:JZ=>actualFirstHeldUsedOriginalPr432 (U x.1) step.L step.J cutN cutOut RawT
      step.hL hNM axialDecode member decode δF δQ Cn hard soft step v (sourceConfig M cutOut W)
      a b hδ R regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension x.2 p):=by
  let X0:=fun x:JZ=>RawX x actualFirstIdentityChannel432
  have hs:=actualFirstJointFrozenUsedRawSixChordsMeasurable432 step hNM cutF cutN cutOut W T hUnit
    hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy
    RawT axialDecode member decode δF δQ Cn hδ a b hUnique actualFirstIdentityChannel432
  have hshape:∀p:F,∃s:Finset(NativeSite (N*2).val),∀x:JZ,
      actualOriginalFineFaceIncident (X0 x) p=s:=by
    intro p
    exact ⟨{toNativeSite p.1,toNativeSite (advance p.1 (orderedFaceAxis p.2 0)),
      toNativeSite (advance p.1 (orderedFaceAxis p.2 1)),
      toNativeSite (advance (advance p.1 (orderedFaceAxis p.2 0)) (orderedFaceAxis p.2 1))},fun _=>rfl⟩
  have hpr:=actualFirstHeldPrNumericalMeasurable432 X0 v.t (fun _=>rfl) χ hχ δ W0
    regular Sf Sn selectedK originalSupport
    (fun x e=>actualHeldBroadChartValue432 Win (RowsZ x) (Real.sqrt y)⁻¹ chart
      (actualHeldCompletion used x.2 unused) e.1)
    (fun x e=>actualHeldBroadChartValue432 Win (RowsZ x) (Real.sqrt y)⁻¹ haarExtension
      (actualHeldCompletion used x.2 unused) e.1*actualHeldRegularHaarRatio432 Win (RowsZ x)
      (Real.sqrt y)⁻¹ (actualHeldCompletion used x.2 unused) e.1)
    (fun e=>actualFirstJointHeldChartMeasurable432 step hNM cutF cutN cutOut W T hUnit hard soft v
      R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy chart hc e.1)
    (fun e=>(actualFirstJointHeldChartMeasurable432 step hNM cutF cutN cutOut W T hUnit hard soft v
      R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy haarExtension ho e.1).mul
      (actualFirstJointHeldHaarMeasurable432 step hNM cutF cutN cutOut W T hUnit hard soft v
        R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy e.1))
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hshape p
  unfold actualFirstHeldUsedOriginalPr432 actualFirstOriginalHeldPrValue432
  simp only [actualFirstHeldFullRawTaggedInput_used432,actualFirstRawDefaultValue432]
  exact hpr

end Step17Source.Occupied.Marked
