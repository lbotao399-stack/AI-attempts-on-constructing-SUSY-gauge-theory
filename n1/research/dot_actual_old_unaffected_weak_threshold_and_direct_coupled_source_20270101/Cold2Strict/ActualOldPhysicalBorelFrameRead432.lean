import ActualOldPhysicalBorelFrameBank432
import ActualOldCompactAnyAuxiliaryWeakCap432

/-! Actual original finite ordered physical compact frame law:
the same minimizing cost and same auxiliary common-left angle
can be Borel-selected on every fixed geometry, not only weak
fields. No measurable choice of comparison gauge is needed.
Rough nonzero predictor and inverse H are not asserted. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
open Set Filter TopologicalSpace
set_option maxHeartbeats 1500000
set_option profiler true
set_option maxRecDepth 5000
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]



variable (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
variable (B:ActualOldPhysicalBorelFrameBank432 r lift σ)

def actualOldPhysicalBorelFrameRead432(U:Config n):FrameVec I:=
  fun p=>actualOldCompactLogVector432 (B.c (B.h U)*B.h U p.1) p.2

theorem actualOldPhysicalBorelFrameReadMeasurable432:
    Measurable (actualOldPhysicalBorelFrameRead432 r lift σ B):=by
  apply measurable_pi_iff.mpr
  intro p
  have hc:Measurable (fun U:Config n=>B.c (B.h U)):=B.cBorel.comp B.hBorel
  have hh:Measurable (fun U:Config n=>B.h U p.1):=(measurable_pi_apply p.1).comp B.hBorel
  have hp:Measurable (fun U:Config n=>B.c (B.h U)*B.h U p.1):=hc.mul hh
  exact (measurable_pi_apply p.2).comp (actualOldCompactLogVectorBorel432.comp hp)

theorem actualOldPhysicalBorelFrameReadMeanzero432(U:Config n)(a:Fin 3):
    ∑i:I,actualOldPhysicalBorelFrameRead432 r lift σ B U (i,a)=0:=
  actualOldCompactMeanAngleZero432 (B.h U) (B.c (B.h U)) (B.cmin (B.h U))
    (actualOldCompactMeanMinChordLtTwo432 (B.h U) (B.c (B.h U)) (B.cmin (B.h U))) a

theorem actualOldPhysicalBorelFrameReadMin432(U:Config n):
    ∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) (fun i=>actualFrameExpGroup (fun a=>actualOldPhysicalBorelFrameRead432 r lift σ B U (i,a)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q:=by
  intro q
  have hexp:∀i,actualFrameExpGroup (fun a=>actualOldPhysicalBorelFrameRead432 r lift σ B U (i,a))=
      B.c (B.h U)*B.h U i:=by
    intro i
    change actualFrameExpGroup (actualOldCompactLogVector432 (B.c (B.h U)*B.h U i)) = _
    exact actualOldCompactLogExp432 (B.c (B.h U)*B.h U i)
      (actualOldCompactMeanMinChordLtTwo432 (B.h U) (B.c (B.h U)) (B.cmin (B.h U)) i)
  simp_rw [hexp]
  rw [actualOldCompactCostCommonLeft432]
  exact B.hmin U q

theorem actualOldPhysicalBorelFrameReadStationary432(U:Config n):
    actualFrameY U (actualOrderedFrameTable r lift σ) 0 (actualOldPhysicalBorelFrameRead432 r lift σ B U)=0:=
  actualOldCompactMinStationaryFromLogs432 U r lift σ _
    (actualOldPhysicalBorelFrameReadMin432 r lift σ B U)
    (actualOldPhysicalBorelFrameReadMeanzero432 r lift σ B U)

theorem actualOldPhysicalBorelFrameReadWeakCap432(U:Config n)(r0:I)(g:Site n→SU2)(ε:ℝ)
    (hε:0≤ε)(hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable r lift σ) i j o)≤ε):
    ∀i a,|actualOldFrameLogGauge432 (g r) (actualOldPhysicalBorelFrameRead432 r lift σ B U) (i,a)|≤
      actualOldCompactWeakLogBound432 I ε:=
  actualOldCompactAnyAuxiliaryWeakCap432 U r lift σ (B.h U) (B.c (B.h U)) r0 g ε hε
    (B.hmin U) (B.cmin (B.h U)) hW
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelFrameReadMeasurable432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelFrameReadStationary432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelFrameReadWeakCap432
