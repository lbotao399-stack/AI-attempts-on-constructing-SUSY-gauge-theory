import ActualOldNativeOrderedRootReadNorm432
/-! The actual original growing polynomial root transfer, at the
total demanded derivative order K. Each sublist's exponent is
bounded by that same K-weight, so ordered split products consume
one source-root factor rather than two. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem actualOldNativePhysicalRootTransferFull432(o x y:NativeSite m)(P k j:ℕ)(hj:j≤k):
    (actualOldNativeRootWeight432 o y P)^j≤
      (actualOldNativeRootWeight432 o x P)^j*(1+dist x y)^(P*k):=by
  have hτ:=actualOldNativeRootWeightTransfer432 o x y P (dist x y) le_rfl
  have h0:0≤actualOldNativeRootWeight432 o y P:=by unfold actualOldNativeRootWeight432;positivity
  have h1:0≤actualOldNativeRootWeight432 o x P:=by unfold actualOldNativeRootWeight432;positivity
  have hbase:1≤1+dist x y:=by linarith [dist_nonneg (x:=x) (y:=y)]
  refine (pow_le_pow_left₀ h0 hτ _).trans ?_
  rw [mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.mul_le_mul_left P hj))
    (pow_nonneg h1 _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalRootTransferFull432
