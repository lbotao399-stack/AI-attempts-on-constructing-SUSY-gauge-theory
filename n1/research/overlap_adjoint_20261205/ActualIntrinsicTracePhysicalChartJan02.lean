import ActualIntrinsicLocalSeedCompletionJan02
import ActualExplicitGaugeChartWithCopyQJan02
import ActualOldCurrentUsedColorSaturation432
import ActualEmittedCrossTraceSaturationJan02

/-! The actual local canonical chart with no global class
representative. Use complete actual physical Bad(V), literal
local fine/noise selected bits and same sampled T0/Qcopy
(original total source), exact Raw and colored Z image of
the intrinsic trace. Unused completion zero is proof-level
outside the true color-saturated Used, not another law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualOutputBadMagnitudeCoverage851
noncomputable section
variable {N M:ℕ+}{Read Key I J:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (q:ActualIntrinsicSeedBitQueryJan02 (F:=RegisteredFace N.val)
    (B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (r:ℝ)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (raw:Finset (Link N.val))(colored:Finset (Link N.val×Fin 3))
variable (y:ℝ)(hy:0<y)
local notation "X"=>actualExplicitCopiedInputQJan02 P V v cut Qcopy actualFirstIdentityChannel432
local notation "Bad"=>actualOutputBadSites X
local notation "sites"=>generatedSeedSites X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  q.fineYes q.noiseYes Bad
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w"=>actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
local instance : DecidableEq Act:=Classical.decEq _

/-- Actual candidate colored explicit coordinates decoded
in the canonical physical active subtype, no global original
occurrence number. A locally present true path must have all
of its original explicit Z colors in this range. -/
def actualIntrinsicLocalZJan02:Finset Act:=by
  classical exact Finset.univ.filter (fun i=>w.loc i∈colored)

theorem actualIntrinsicLocalZMemJan02(i:Act):
    i∈actualIntrinsicLocalZJan02 P V v cut Qcopy q r colored↔w.loc i∈colored:=by
  simp [actualIntrinsicLocalZJan02]

/-- This is literally the original physical gauge chart
constructor on the actual intrinsic trace Raw/Z registry.
Outside actual Bad(V) is retained in selected site geometry;
outside unqueried fine/noise is empty. Not a global
admitted class chart or independently fitted branch. -/
def actualIntrinsicLocalSaturatedZJan02:Finset Act:=
  actualOldUsedColorSaturated432 w ∅
    (actualIntrinsicLocalZJan02 P V v cut Qcopy q r colored)

/-- The original explicit colored registry is unchanged. Only
the sampled coordinate set closes each already registered link
under all three active colors, as in the original master. -/
def actualIntrinsicTraceChartJan02:
    ActualOrdinaryHeldPhysicalCoordinates N Act (ActualOldAllChannelInputRow432 N M):=
  actualExplicitGaugeChartWithCopyQJan02 P V T v cut sites r UF dchart cfrozen χfrozen
    raw (actualIntrinsicLocalSaturatedZJan02 P V v cut Qcopy q r colored) (fun _=>0) y hy Qcopy

theorem actualIntrinsicTraceChartRowsJan02:
    (actualIntrinsicTraceChartJan02 P V T v cut Qcopy q r UF dchart cfrozen χfrozen raw colored y hy).rows=
      actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy:=rfl

theorem actualIntrinsicTraceChartUsedJan02:
    (actualIntrinsicTraceChartJan02 P V T v cut Qcopy q r UF dchart cfrozen χfrozen raw colored y hy).used=
      actualOldUsedColorSaturated432 w raw
        (actualIntrinsicLocalZJan02 P V v cut Qcopy q r colored):=by
  classical
  change actualOldComponentCoordinates432 w raw
    (actualIntrinsicLocalSaturatedZJan02 P V v cut Qcopy q r colored)=_
  ext i
  change (i∈actualOldUsedCoordinates432 w raw ∪
    actualIntrinsicLocalSaturatedZJan02 P V v cut Qcopy q r colored)↔_
  simp only [Finset.mem_union,actualOldUsedCoordinates_mem432,
    actualIntrinsicLocalSaturatedZJan02,actualOldUsedColorSaturationMem432,
    Finset.notMem_empty,false_or]

/-- Literal actual output Bad is used independently of the
trace event. Every failed coarse physical face supplies its
actual flag seed, even if no remote flagged K covers it.
This is the real upstream requirement for full Gram floor. -/
theorem actualIntrinsicTraceBadCoverageJan02(p:RegisteredFace M.val)
    (hp:X.tc<chord (X.coarseGroup p)):
    ∃s0:actualChosenSeeds q.fineYes q.noiseYes Bad,toNativeSite (X.cx p)∈sites s0:=by
  classical
  let x:=toNativeSite (X.cx p)
  have hb:x∈Bad:=actualFlaggedFaceBaseInBad X p hp
  let s0:actualChosenSeeds q.fineYes q.noiseYes Bad:=⟨.inr (.inr x),by simp [actualChosenSeeds,hb]⟩
  exact ⟨s0,by simp [generatedSeedSites,s0,x]⟩

end
end Step17Source.Occupied.Marked
