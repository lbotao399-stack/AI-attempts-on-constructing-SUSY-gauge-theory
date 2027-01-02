import OriginalActualReplicaParent851
import Step05ActualNativeDirectCellWindow432
import Step05ActualNativePhysicalDescriptorCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance parentReachMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
theorem actualOldNativeParentAdvanceDist432(L:ℕ)(hn:n=L*m)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (advance x j))≤1:=by
  classical
  change (nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (advance x j)):ℝ)≤1
  have h:nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (advance x j))≤1:=by
    apply Nat.find_min' (existsRadius _ _)
    refine ⟨fun i=>if j=i ∧ crosses L x j then 1 else 0,?_,?_⟩
    · funext i
      unfold torusShift
      rw [parentAdvance L hn x j i]
      by_cases h:j=i ∧ crosses L x j
      · simp only [if_pos h,Int.cast_one]
      · simp only [if_neg h,Int.cast_zero]
    · intro i
      change |(if j=i ∧ crosses L x j then 1 else 0:ℤ)|≤(1:ℤ)
      by_cases h:j=i ∧ crosses L x j
      · rw [if_pos h];norm_num
      · rw [if_neg h];norm_num
  exact_mod_cast h

theorem actualOldNativeParentStepDist432(L:ℕ)(hn:n=L*m)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(s:Step):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (stepEnd x s))≤1:=by
  rcases s with j|j
  · exact actualOldNativeParentAdvanceDist432 L hn x j
  · have h:=actualOldNativeParentAdvanceDist432 L hn (retreat x j) j
    rw [advance_retreat,dist_comm] at h
    exact h

theorem actualOldNativeParentPathDist432(L:ℕ)(hn:n=L*m)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (endSigned x p))≤(p.length:ℝ):=by
  induction p generalizing x with
  | nil=>simp [endSigned]
  | cons s p ih=>
    change dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (endSigned (stepEnd x s) p))≤_
    have h:=dist_triangle (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (stepEnd x s))
      (nativeCenteredParent (m:=m) L (endSigned (stepEnd x s) p))
    exact h.trans (by
      simp
      linarith [actualOldNativeParentStepDist432 L hn x s,ih (stepEnd x s)])

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeParentAdvanceDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeParentPathDist432
