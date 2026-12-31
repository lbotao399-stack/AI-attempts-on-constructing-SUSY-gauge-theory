import Step05ActualFirstFrozenAffineMeanCovariance432

/-! First actual measured selected row family under moving frozen
Haar group arguments. L and original windows fixed by actual chosen
geometry/tags/copy; only f varies through exact original log. -/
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


def actualFirstMeasuredFrozenRows432(z:Z):
    Rows (FineCol N) (AffineSlot F B H):=
  actualFirstMeasuredSelectedRowsFromTable432 N M hard soft v cutF cutOut (cutOut+1)
    W R (fun _=>1/384) T hUnit Sites r tree (FrozenVec z)

theorem actualFirstMeasuredFrozenRowsLinearEq432(z z':Z)(a:AffineSlot F B H)(q:FineCol N):
    (actualFirstMeasuredFrozenRows432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R Sf Sn Bad r tree UF aCap χ z).L a q=
    (actualFirstMeasuredFrozenRows432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R Sf Sn Bad r tree UF aCap χ z').L a q:=rfl

include hUF hχ in
theorem actualFirstMeasuredFrozenRowsOffsetMeasurable432(a:AffineSlot F B H):
    Measurable (fun z=>(actualFirstMeasuredFrozenRows432 step hNM cutF cutN cutOut W T hUnit
      hard soft v R Sf Sn Bad r tree UF aCap χ z).f a):=by
  classical
  unfold actualFirstMeasuredFrozenRows432 actualFirstMeasuredSelectedRowsFromTable432
    actualFirstMeasuredSelectedRows432 compoundSelectedRows
  dsimp
  split
  · apply measurable_const.add
    apply Finset.measurable_sum _
    intro q _
    apply measurable_const.mul
    unfold compoundFrozenVec
    split
    · exact actualFirstFrozenPhysicalVectorMeasurable432 N cutF UF (fun _=>Copy)
        hUF measurable_const aCap χ hχ q
    · exact measurable_const
  · exact measurable_const

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstMeasuredFrozenRowsOffsetMeasurable432
