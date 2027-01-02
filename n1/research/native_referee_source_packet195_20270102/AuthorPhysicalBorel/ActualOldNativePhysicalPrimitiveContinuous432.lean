import ActualOldNativeFirstPathShapes432
import ActualOldNativeFixedCountableCoeffMeasurable432
import Mathlib.Analysis.CStarAlgebra.Classes
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeAdjColorContinuous432(a b:Fin 3):
    Continuous (fun U:SU2=>adjColor U a b):=by
  have hf:Continuous (fundamental:SU2→Mat2):=by
    unfold fundamental XuGap.ActualSU2HaarU01.mat
    exact continuous_subtype_val.comp continuous_subtype_val
  have hm:Continuous (fun U:SU2=>colorBasis a*fundamental U*colorBasis b*star (fundamental U)):=
    (((continuous_const.mul hf).mul continuous_const).mul hf.star)
  unfold adjColor traceReal Matrix.trace
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp hm)

variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
theorem actualOldNativeSignedTransportMeasurable432(x:Site n)(p:List Step):
    Measurable (fun U:Config n=>signedTransport U x p):=by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons s p ih=>
    have hs:Measurable (fun U:Config n=>stepUnit U x s):=by
      cases s with
      | inl j=>exact measurable_pi_apply (x,j)
      | inr j=>exact (measurable_pi_apply (retreat x j,j)).inv
    exact hs.mul (ih (stepEnd x s))
theorem actualOldNativeAdjointPathEntryMeasurable432(U:Z→Config n)(hU:Measurable U)(x:Site n)(p:List Step)(c d:Fin 3):
    Measurable (fun z=>actualOldNativeAdjointBlock432 (signedTransport (U z) x p) c d):=
  Complex.continuous_ofReal.measurable.comp ((actualOldNativeAdjColorContinuous432 c d).measurable.comp
    ((actualOldNativeSignedTransportMeasurable432 x p).comp hU))
theorem actualOldNativeBareCutShiftContinuous432(cut:NativeSite n)(μ:Fin 4): Continuous (fun U:Config n=>actualOldNativeBareCutShift432 cut U μ):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h:j.1=advance i.1 μ ∧ i.2.1=j.2.1
  · simp only [actualOldNativeBareCutShift432,if_pos h]
    exact continuous_const.mul (Complex.continuous_ofReal.comp ((actualOldNativeAdjColorContinuous432 i.2.2 j.2.2).comp (continuous_apply (i.1,μ))))
  · simp only [actualOldNativeBareCutShift432,if_neg h]
    exact continuous_const
theorem actualOldNativeBareCutHContinuous432(cut:NativeSite n): Continuous (fun U:Config n=>actualOldNativeBareCutH432 cut U):=by
  unfold actualOldNativeBareCutH432
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_finset_sum
  intro μ _
  let hs:=actualOldNativeBareCutShiftContinuous432 cut μ
  have hc:Continuous (fun _:Config n=>(1/2:ℂ)):=continuous_const
  exact (continuous_const.sub (hc.smul (hs.add hs.star))).add (continuous_const.mul (hc.smul (hs.sub hs.star)))
theorem actualOldNativeBareCutSlackContinuous432(cut:NativeSite n): Continuous (fun U:Config n=>actualOldNativeBareCutSlack432 cut U):=by
  unfold actualOldNativeBareCutSlack432 slack
  have hc:Continuous (fun _:Config n=>(1/256:ℂ)):=continuous_const
  exact continuous_const.sub (hc.smul ((actualOldNativeBareCutHContinuous432 cut).pow 2))
theorem actualOldNativeBareSiteBlockHSContinuous432(x y:Site n): Continuous (fun A:Op n=>actualOldNativeBareSiteBlockHSsq432 A x y):=by
  unfold actualOldNativeBareSiteBlockHSsq432
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  intro b _
  exact (((continuous_apply (y,b.1,b.2)).comp (continuous_apply (x,a.1,a.2))).norm.pow 2)
theorem actualOldNativeBareCappedBlocksContinuous432(k:ℕ): Continuous (actualOldNativeBareCappedBlocks432 (n:=n) k):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold actualOldNativeBareCappedBlocks432 actualOldNativeBareBlockProfile432
  exact (Complex.continuous_ofReal.comp (Real.smoothTransition.continuous.comp ((continuous_const.sub ((actualOldNativeBareSiteBlockHSContinuous432 i.1 j.1).div_const _)).div_const _))).mul ((continuous_apply j).comp (continuous_apply i))
theorem actualOldNativeBareCutCappedPowerContinuous432(cut:NativeSite n)(k:ℕ): Continuous (fun U:Config n=>actualOldNativeBareCutCappedPower432 cut U k):=
  (actualOldNativeBareCappedBlocksContinuous432 k).comp ((actualOldNativeBareCutSlackContinuous432 cut).pow k)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjColorContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedTransportMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutCappedPowerContinuous432
