import Step05ActualFirstJointFrozenUsedRawMeasurable432
import Step05ActualFirstHeldPhysicalPrMeasurable432

/-! Same joint UF→moving f and local μ→same physical current/mean
row and chart coordinate. Original mean row sets all centered
active coordinates zero, not a fixed reference across UF. -/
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
theorem actualFirstJointHeldCoordinateMeasurable432(q:Link(N*2).val×Fin 3):
    Measurable (fun x:JZ=>actualHeldCoordinate Win (RowsZ x) (Real.sqrt y)⁻¹
      (actualHeldCompletion used x.2 unused) q) := by
  have hL:∀a q,Measurable (fun x:JZ=>(RowsZ x).L a q):=by intro a q;exact measurable_const
  have hf:∀a,Measurable (fun x:JZ=>(RowsZ x).f a):=fun a=>
    (actualFirstMeasuredFrozenRowsOffsetMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R Sf Sn Bad r tree UF hUF aCap χ hχ a).comp measurable_fst
  have hz:∀i:Active,Measurable (fun x:JZ=>actualHeldCompletion used x.2 unused i):=by
    intro i
    classical
    by_cases hi:i∈used
    · simpa [actualHeldCompletion,hi] using (measurable_pi_apply (⟨i,hi⟩:used)).comp
        (measurable_snd : Measurable (fun x:JZ=>x.2))
    · simp only [actualHeldCompletion,hi,dif_neg]
      exact measurable_const
  exact actualHeldCoordinate_measurable432 Win RowsZ hL hf
    (fun x:JZ=>actualHeldCompletion used x.2 unused) hz _ q

include hUF hχ in
theorem actualFirstJointHeldAffineCurrentMeasurable432(k:AffineSlot F B H):
    Measurable (fun x:JZ=>actualFirstHeldAffineCurrent432 (U x.1) x.2 k):=by
  simp only [actualFirstHeldAffineCurrent_read432]
  apply Measurable.add
  · exact (actualFirstMeasuredFrozenRowsOffsetMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R Sf Sn Bad r tree UF hUF aCap χ hχ k).comp measurable_fst
  · apply Finset.measurable_sum _
    intro i _
    apply measurable_const.mul
    exact actualFirstJointHeldCoordinateMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R radius Sf Sn Bad r tree UF hUF aCap χ hχ used unused y hy (Win.loc i)

include hUF hχ in
theorem actualFirstJointHeldAffineMeanMeasurable432(k:AffineSlot F B H):
    Measurable (fun x:JZ=>actualFirstHeldAffineMean432 (U x.1) k):=by
  have hm:∀i:Active,Measurable (fun x:JZ=>Win.mean (RowsZ x) i):=by
    intro i
    let A0:=actualFirstNativeRows432 cutF
      (actualFirstMeasuredSelectedRowsFromTable432 N M hard soft v cutF cutOut (cutOut+1) W R
        (fun _=>1/384) T hUnit Sites r tree (fun _=>0))
    apply actualFirstFrozenAffineMeanMeasurable432 Win RowsZ A0
    · intro z a q
      rfl
    · intro a
      exact (actualFirstMeasuredFrozenRowsOffsetMeasurable432 step hNM cutF cutN cutOut W T hUnit
        hard soft v R Sf Sn Bad r tree UF hUF aCap χ hχ a).comp measurable_fst
  unfold actualFirstHeldAffineMean432
  apply Measurable.add
  · exact (actualFirstMeasuredFrozenRowsOffsetMeasurable432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R Sf Sn Bad r tree UF hUF aCap χ hχ k).comp measurable_fst
  · apply Finset.measurable_sum _
    intro i _
    exact measurable_const.mul (hm i)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstJointHeldAffineMeanMeasurable432
