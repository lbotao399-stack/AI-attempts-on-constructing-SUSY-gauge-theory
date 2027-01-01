import ActualOldCompactBorelSelectorComplete432
import ActualOldCompactGlobalStationaryAllSites432
import ActualOldCompactBasedPairWeakReads432
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn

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
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 5000
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactPathContinuous432(x:Site n)(p:List Step):
    Continuous (fun U:Config n=>signedTransport U x p):=by
  induction p generalizing x with
  | nil=>exact continuous_const
  | cons s p ih=>
    change Continuous (fun U:Config n=>stepUnit U x s*signedTransport U (stepEnd x s) p)
    apply Continuous.mul _ (ih _)
    cases s with
    | inl j=>exact continuous_apply (x,j)
    | inr j=>exact (continuous_apply (retreat x j,j)).inv

theorem actualOldCompactBasedPairContinuous432(r:Site n)(lift:I→LiftVector)
    (σ:FrameOrder)(i j:I)(o:FrameOrder):
    Continuous (fun U:Config n=>actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o):=by
  unfold actualOldOrderedCompactBasedPair432
  simp only [actualOldFramePathGroupAtZero432]
  exact ((actualOldCompactPathContinuous432 _ _).mul (actualOldCompactPathContinuous432 _ _)).mul
    (actualOldCompactPathContinuous432 _ _)

theorem actualOldCompactFullCostJointContinuous432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    Continuous (fun p:Config n×(I→SU2)=>totalCost
      (actualOldOrderedCompactBasedPair432 p.1 (actualOrderedFrameTable r lift σ)) (fun _=>1/24) p.2):=by
  unfold totalCost pairCost
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  apply continuous_finset_sum
  intro o ho
  have hi':Continuous (fun p:Config n×(I→SU2)=>p.2 i):=(continuous_apply i).comp continuous_snd
  have hj':Continuous (fun p:Config n×(I→SU2)=>p.2 j):=(continuous_apply j).comp continuous_snd
  have hp:Continuous (fun p:Config n×(I→SU2)=>
    actualOldOrderedCompactBasedPair432 p.1 (actualOrderedFrameTable r lift σ) i j o):=
    (actualOldCompactBasedPairContinuous432 r lift σ i j o).comp continuous_fst
  exact continuous_const.mul ((actualOldCompactChordContinuous432.comp ((hi'.mul hp).mul hj'.inv)).pow 2)

theorem actualOldCompactMeanAngleJointContinuous432:
    Continuous (fun p:(I→SU2)×SU2=>actualOldCompactMeanAngleCost432 p.1 p.2):=by
  unfold actualOldCompactMeanAngleCost432
  apply continuous_finset_sum
  intro i _
  exact (actualOldCompactAngleContinuous432.comp (continuous_snd.mul
    ((continuous_apply i).comp continuous_fst))).pow 2

theorem actualOldCompactLogVectorBorel432:Measurable (actualOldCompactLogVector432:SU2→Fin 3→ℝ):=by
  apply measurable_pi_iff.mpr
  intro c
  have ha:Measurable (angle:SU2→ℝ):=actualOldCompactAngleContinuous432.measurable
  have hscale:Measurable (fun u:SU2=>angle u/Real.sin (angle u)):=ha.div (Real.continuous_sin.measurable.comp ha)
  have him:∀i j:Fin 2,Measurable (fun u:SU2=>(fundamental u i j).im):=fun i j=>
    (Complex.continuous_im.comp ((continuous_apply j).comp
      ((continuous_apply i).comp actualOldCompactFundamentalContinuous432))).measurable
  have hre:∀i j:Fin 2,Measurable (fun u:SU2=>(fundamental u i j).re):=fun i j=>
    (Complex.continuous_re.comp ((continuous_apply j).comp
      ((continuous_apply i).comp actualOldCompactFundamentalContinuous432))).measurable
  fin_cases c
  · change Measurable (fun u:SU2=>(angle u/Real.sin (angle u))*(fundamental u 0 1).im)
    exact hscale.mul (him 0 1)
  · change Measurable (fun u:SU2=>(angle u/Real.sin (angle u))*(fundamental u 0 1).re)
    exact hscale.mul (hre 0 1)
  · change Measurable (fun u:SU2=>(angle u/Real.sin (angle u))*(fundamental u 0 0).im)
    exact hscale.mul (him 0 0)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactFullCostJointContinuous432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogVectorBorel432
