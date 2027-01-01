import ActualOldLocalFlatWeightedRowEnergyRebound432

/-! Literal identity-channel direct/noise normalization of
ActualOldAllChannelRawL432: sqrt(1/384)*sqrt(cd or κ), with the
noise minus sign disappearing only after taking squares. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
theorem actualOldFlatIdentityRowWeight432 (c x:ℝ)(hc:0≤c):
    (Real.sqrt (1/384:ℝ)*Real.sqrt c*x)^2=(Real.sqrt (c/384)*x)^2:=by
  rw [←Real.sqrt_mul (by norm_num : 0≤(1/384:ℝ))]
  congr 2
  ring

theorem actualOldFlatIdentityNoiseRowWeight432 (κ x:ℝ)(hκ:0≤κ):
    (-Real.sqrt (1/384:ℝ)*Real.sqrt κ*x)^2=(Real.sqrt (κ/384)*x)^2:=by
  rw [neg_mul,neg_mul,neg_sq,actualOldFlatIdentityRowWeight432 κ x hκ]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFlatIdentityRowWeight432
#print axioms Step17Source.Occupied.Marked.actualOldFlatIdentityNoiseRowWeight432
