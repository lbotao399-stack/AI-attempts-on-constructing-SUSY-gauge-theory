import Step05ActualNativePhysicalJetSupport432
import ActualOldNativeParentPathLipschitzRebound432

/-! Exact rooted distance of each original stored path occurrence.
Negative link anchors reside at the true predecessor, and all
face links are reached after the original transport endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local instance jetRootMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem rawTopNativeOrderedJetReadDistance432(L:ℕ)(hn:n=L*m)(x:Site n)(p:List Step)
    (l:Link n)(hl:l∈rawTopNativeOrderedReadLinks432 x p):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L l.1)≤(p.length:ℝ):=by
  induction p generalizing x with
  | nil=>simp [rawTopNativeOrderedReadLinks432] at hl
  | cons s p ih=>
    simp only [rawTopNativeOrderedReadLinks432,List.mem_cons] at hl
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases hl with hl|hl
    · subst l
      cases s with
      | inl j=>simp [rawTopNativeStoredRead432];positivity
      | inr j=>
        exact (actualOldNativeParentStepDist432 L hn x (.inr j)).trans (by
          have hp:0≤(p.length:ℝ):=Nat.cast_nonneg _
          linarith)
    · have h1:=actualOldNativeParentStepDist432 L hn x s
      have h2:=ih (stepEnd x s) hl
      have ht:=dist_triangle (nativeCenteredParent (m:=m) L x)
        (nativeCenteredParent (m:=m) L (stepEnd x s)) (nativeCenteredParent (m:=m) L l.1)
      linarith

theorem rawTopNativeCovJetReadDistance432(L:ℕ)(hn:n=L*m)
    (x:Site n)(p:List Step)(i j:Fin 4)(l:Link n)(hl:l∈rawTopNativeCovReadLinks432 x p i j):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L l.1)≤(p.length:ℝ)+4:=by
  unfold rawTopNativeCovReadLinks432 at hl
  rcases List.mem_append.mp hl with hl|hl
  · exact (rawTopNativeOrderedJetReadDistance432 L hn x p l hl).trans (by linarith)
  · have h1:=actualOldNativeParentPathDist432 L hn x p
    have h2:=rawTopNativeOrderedJetReadDistance432 L hn (endSigned x p) (rawTopPhysicalFaceRoute432 i j) l hl
    simp [rawTopPhysicalFaceRoute432] at h2
    have ht:=dist_triangle (nativeCenteredParent (m:=m) L x)
      (nativeCenteredParent (m:=m) L (endSigned x p)) (nativeCenteredParent (m:=m) L l.1)
    linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCovJetReadDistance432
