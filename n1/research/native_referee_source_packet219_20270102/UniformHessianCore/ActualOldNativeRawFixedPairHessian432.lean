import ActualOldNativeRawFixedPairHessianCore432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section

theorem pairHessianMetricRadius432(η:ℝ)(hη:0<η):
  ∃r:ℝ,0<r∧∀az:PairAll432,
      dist az ((fun i j=>(1:Mat2) i j),0)<r→
      dist (pairHessianEntries432 az.1 az.2)
        (pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0)<η:=by
  exact Metric.continuousAt_iff.mp pairHessianEntriesContinuous432.continuousAt η hη
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.pairHessianMetricRadius432
