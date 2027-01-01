import ActualOldFrameAmbientVelocitySmooth432
import ActualOldCompactGivenMinSameRaw432
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! For a fixed actual finite frame roster, the original implicit velocity has
a finite bound on a bounded coordinate set under the already established
uniform inverse norm bound. Physical ambient array is the same compact SU2
configuration, never an independently sampled reverse array. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff Topology
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldFrameAmbient432 n
local notation "E"=>F×(A×Z)

theorem actualOldPhysicalAmbientContinuous432:
    Continuous (actualOldFrameAmbientPhysical432:Config n→F):=by
  unfold actualOldFrameAmbientPhysical432
  apply Continuous.prodMk
  · apply continuous_pi
    intro e
    exact actualOldCompactFundamentalContinuous432.comp (continuous_apply e)
  · apply continuous_pi
    intro e
    exact actualOldCompactFundamentalContinuous432.comp (continuous_apply e).inv

theorem actualOldPhysicalAmbientCompact432:
    IsCompact (Set.range (actualOldFrameAmbientPhysical432:Config n→F)):=
  isCompact_range actualOldPhysicalAmbientContinuous432

theorem actualOldCompactPhysicalSlopeBound432(W:ActualFramePairRoutes n I J)(b:A)(R:ℝ):
    ∃B:ℝ,0≤B∧∀U:Config n,∀z:Z,‖z‖≤R→
      ‖actualOldAmbientInputSlope432 (actualOldFrameAmbientPhysical432 U) W 0 z b‖≤B:=by
  let K:Set E:=Set.range (actualOldFrameAmbientPhysical432:Config n→F)×ˢ
    ({(0:A)}×ˢMetric.closedBall (0:Z) R)
  have hK:IsCompact K:=actualOldPhysicalAmbientCompact432.prod
    (isCompact_singleton.prod (isCompact_closedBall _ _))
  let f:E→ℝ:=fun p=>‖actualOldAmbientInputSlope432 p.1 W p.2.1 p.2.2 b‖
  have hf:Continuous f:=(actualOldAmbientInputSlopeSmooth432 W b).continuous.norm
  obtain ⟨B,hB⟩:BddAbove (f '' K):=hK.bddAbove_image hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro U z hz
  apply le_trans _ (le_max_left _ _)
  apply hB
  refine ⟨(actualOldFrameAmbientPhysical432 U,(0,z)),?_,rfl⟩
  exact ⟨⟨U,rfl⟩,rfl,by simpa [Metric.mem_closedBall,dist_zero_right] using hz⟩

theorem actualOldCompactPhysicalVelocityBound432(W:ActualFramePairRoutes n I J)(b:A)(R:ℝ):
    ∃B:ℝ,0≤B∧∀U:Config n,∀z:Z,‖z‖≤R→
      ‖(actualFrameJacobian U W 0 z)⁻¹‖≤2→
      ‖actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U) W z b‖≤B:=by
  obtain ⟨B,hB,hS⟩:=actualOldCompactPhysicalSlopeBound432 W b R
  refine ⟨2*B,by positivity,?_⟩
  intro U z hz hi
  unfold actualOldAmbientVelocity432
  rw [norm_neg,actualOldAmbientJacobianPhysical432]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul hi (hS U z hz) (norm_nonneg _) (by norm_num))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalAmbientCompact432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactPhysicalVelocityBound432
