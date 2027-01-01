import ActualOldNativeOrderedReadRestriction432
import ActualOldNativeWeakPhysicalGeometry432
/-! Original root-polynomial external mark normalization on the
actual stored coarse read roster. One t factor per mark is kept
separate; the original growing weight tau(o,x)=(1+d(o,x))^P
transfers to the actual row/path anchor before any derivative bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

def actualOldNativeRootWeight432(o x:NativeSite m)(P:ℕ):ℝ:=(1+dist o x)^P

theorem actualOldNativeRootWeightTransfer432(o x y:NativeSite m)(P:ℕ)(R:ℝ)
    (hR:dist x y≤R):
    actualOldNativeRootWeight432 o y P≤
      actualOldNativeRootWeight432 o x P*(1+R)^P:=by
  have h0:0≤R:=dist_nonneg.trans hR
  have htri:=dist_triangle o x y
  have hmul:0≤dist o x*R:=mul_nonneg dist_nonneg h0
  have ht:1+dist o y≤(1+dist o x)*(1+R):=by nlinarith
  unfold actualOldNativeRootWeight432
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) ht _

theorem actualOldNativeOrderedRootReadNorm432(E:Finset (Link m))(a:ActualFrameInput m)
    (o x:NativeSite m)(P:ℕ)(t R:ℝ)(ht:0≤t)(hR:0≤R)
    (hdir:∀e:Link m,∀c:Fin 3,|a (e,c)|≤t*actualOldNativeRootWeight432 o (toNativeSite e.1) P)
    (hreach:∀e∈E,dist x (toNativeSite e.1)≤R):
    ‖actualOldNativeMarkReadRestriction432 E a‖≤
      t*actualOldNativeRootWeight432 o x P*(1+R)^P:=by
  apply actualOldNativeMarkReadRestrictionNorm432 E a _ (by unfold actualOldNativeRootWeight432;positivity)
  intro e he c
  refine (hdir e c).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (actualOldNativeRootWeightTransfer432 o x (toNativeSite e.1) P R (hreach e he)) ht

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootWeightTransfer432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedRootReadNorm432
