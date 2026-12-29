import XuGap.ActualFarGridReadSum
noncomputable section
open Filter Topology MeasureTheory Finset
namespace XuGap
variable {I H:Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)

theorem actualFarWeightedSymbol_measurable (r:ℝ) (a:I→FourMomentum):
    Measurable (fun p=> (r:ℂ)*∑ j,translationWave (a j) p):=by
  classical
  exact measurable_const.mul
    (actualFarReadSum_bounded Finset.univ (fun j=>translationWave (a j))
      (fun j _=>translationWave_bounded _)).1

theorem actualFarWeightedRead (r:ℝ) (a:I→FourMomentum) (v:H):
    S.read (fun p=>(r:ℂ)*∑ j,translationWave (a j) p) v=
      r•∑ j,S.U (a j) v:=by
  classical
  have hB:=actualFarReadSum_bounded Finset.univ (fun j=>translationWave (a j))
    (fun j _=>translationWave_bounded _)
  rw [S.scale _ hB,actualFarReadSum S Finset.univ (fun j=>translationWave (a j))
    (fun j _=>translationWave_bounded _),ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  rfl

#print axioms XuGap.actualFarWeightedSymbol_measurable
#print axioms XuGap.actualFarWeightedRead
end XuGap
