import Step05ActualFirstJointHeldAffineMeasurable432

/-! Literal original joint first regular chart/Haar on moving
conditional mean from same frozen reference and Used coordinates. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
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



include hUF hχ in
theorem actualFirstJointHeldChartMeasurable432
    (chart:Link (N*2).val→(Fin 3→ℝ)→ℝ)(hc:∀e,Measurable (chart e))(e:Link(N*2).val):
    Measurable (fun x:JZ=>actualHeldBroadChartValue432 Win (RowsZ x)
      (Real.sqrt y)⁻¹ chart (actualHeldCompletion used x.2 unused) e):=
  (hc e).comp (measurable_pi_lambda _ (fun c=>
    actualFirstJointHeldCoordinateMeasurable432 step hNM cutF cutN cutOut W T hUnit hard soft v
      R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy (e,c)))

include hUF hχ in
theorem actualFirstJointHeldHaarMeasurable432(e:Link(N*2).val):
    Measurable (fun x:JZ=>actualHeldRegularHaarRatio432 Win (RowsZ x)
      (Real.sqrt y)⁻¹ (actualHeldCompletion used x.2 unused) e):=by
  have hr:Measurable (fun x:JZ=>Real.sqrt (∑c:Fin 3,
    (actualHeldCoordinate Win (RowsZ x) (Real.sqrt y)⁻¹
      (actualHeldCompletion used x.2 unused) (e,c))^2)) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun c _=>
      (actualFirstJointHeldCoordinateMeasurable432 step hNM cutF cutN cutOut W T hUnit
        hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy (e,c)).pow 2))
  exact actualOldOwnerHaarSincRatioMeasurable432.comp hr

end Step17Source.Occupied.Marked
