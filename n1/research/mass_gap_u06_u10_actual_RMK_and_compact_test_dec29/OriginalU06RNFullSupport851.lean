import XuGap.OriginalU06RNFullRegister851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S) (f:SpaceTest)
theorem originalU06RNFullSupport851 (j:ℕ):
    (originalU06RNFullRegister851 M f).cols j*S.resolution.band j=(originalU06RNFullRegister851 M f).cols j:=by
  rw [originalU06RNFullRegister_cols851]
  ext v
  change (actualBlockColumn (originalU06ActualBlock851 M f) j) (S.resolution.band j v)=
    (actualBlockColumn (originalU06ActualBlock851 M f) j) v
  let D:=originalU06ActualBlock851 M f
  have hs:=actualBlockColumn_summable D
    (originalU06Transfer_rows851 D M.degree (originalU06ActualBlock_transfer851 M f)) j
  unfold actualBlockColumn
  change (ContinuousLinearMap.apply ℂ H (S.resolution.band j v)) (∑' k,D k j)=
    (ContinuousLinearMap.apply ℂ H v) (∑' k,D k j)
  rw [(ContinuousLinearMap.apply ℂ H (S.resolution.band j v)).map_tsum hs,
    (ContinuousLinearMap.apply ℂ H v).map_tsum hs]
  apply tsum_congr
  intro k
  exact congrArg (fun A:H→L[ℂ]H=>A v) (originalU06ActualBlock_right851 M f k j)

#print axioms originalU06RNFullSupport851
end
end XuGap.NativeSchwartz
