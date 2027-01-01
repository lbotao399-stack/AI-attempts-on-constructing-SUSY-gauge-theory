import ActualOldNativeRecordTreePatchReachRebound432
import ActualOldNativePhysicalParentMetricUnified432

/-! Literal ordinary centered raw parent along actual stored
signed physical path. A raw positive step either stays in its
physical parent or advances one native coarse step. No assumed
abstract metric compatibility. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem actualOldNativePhysicalParentToNative432(L:ℕ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n):
    toNativeSite (physicalParent (m:=m) L x)=nativeCenteredParent (m:=m) L x:=by
  funext j
  unfold toNativeSite physicalParent
  exact fromNativeSiteCoord _ j

theorem actualOldNativeParentAdvanceDist432(L:ℕ)(hn:n=L*m)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (advance x j))≤1:=by
  classical
  rw [←actualOldNativePhysicalParentToNative432 L x,←actualOldNativePhysicalParentToNative432 L (advance x j),
    physicalParentAdvance L hn x j]
  split
  · let y:=physicalParent (m:=m) L x
    change (nativeSupDist (toNativeSite y) (toNativeSite (advance y j)):ℝ)≤1
    have h:nativeSupDist (toNativeSite y) (toNativeSite (advance y j))≤1:=by
      apply Nat.find_min' (existsRadius _ _)
      refine ⟨fun i=>if j=i then 1 else 0,?_,?_⟩
      · funext i
        unfold torusShift
        change actualOldNativeCoord432 y i+((if j=i then 1 else 0:ℤ):ZMod m)=
          actualOldNativeCoord432 (advance y j) i
        rw [actualOldNativeCoordAdvance432]
        split <;> simp_all
      · intro i
        by_cases h:j=i <;> norm_num [h]
    exact_mod_cast h
  · simp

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

theorem actualOldNativeParentReachDist432(L:ℕ)(hn:n=L*m)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(B:ℕ)
    (h:actualOldNativeReach432 x y B):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L y)≤(B:ℝ):=by
  obtain ⟨p,hp,he⟩:=h
  have h:=actualOldNativeParentPathDist432 L hn x p
  rw [he] at h
  exact h.trans (by exact_mod_cast hp)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeParentReachDist432
