import Step05ActualNativeSignedPolarSupport432
import Step05ActualNativeSignedPhysicalParentPath432

/-! Actual signed transformed root distance of each true physical
stored path occurrence. At most one extra native parent step for
the signed negative predecessor, retained explicitly; no
comparison with an arbitrary shortest wrapped path. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance signedPolarMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local instance :DecidableEq S:=Classical.decEq _

theorem rawTopNativeSignedOrderedJetReadDistance432(L:ℕ)(hn:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (x:Site N.val)(p:List Step)(l:Link N.val)(hl:l∈rawTopNativeOrderedReadLinks432 x p):
    dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h l.1))≤(p.length:ℝ):=by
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
        exact (rawTopNativeSignedPhysicalParentStepDist432 N M L hn cut center h x (.inr j)).trans (by linarith [show (0:ℝ)≤p.length by positivity])
    · let a:=fun x:Site N.val=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)
      have h1:=rawTopNativeSignedPhysicalParentStepDist432 N M L hn cut center h x s
      have h2:=ih (stepEnd x s) hl
      have ht:=dist_triangle (a x) (a (stepEnd x s)) (a l.1)
      change dist (a x) (a l.1)≤_
      linarith

theorem rawTopNativeSignedCovPolarSupportDistance432(L:ℕ)(hn:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (x:Site N.val)(p:List Step)(i j:Fin 4)(q:S)(hq:q∈rawTopNativeSignedCovSlotSupport432 N cut center h x p i j):
    dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (nativeCenteredParent (m:=M.val) L q.1.1)≤(p.length:ℝ)+5:=by
  classical
  unfold rawTopNativeSignedCovSlotSupport432 at hq
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
  have hl:r.1∈rawTopNativeCovReadLinks432 x p i j:=by simpa using hr
  have hPath:dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h r.1.1))≤(p.length:ℝ)+4:=by
    unfold rawTopNativeCovReadLinks432 at hl
    rcases List.mem_append.mp hl with hl|hl
    · exact (rawTopNativeSignedOrderedJetReadDistance432 N M L hn cut center h x p r.1 hl).trans (by linarith)
    · have h1:=rawTopNativeSignedPhysicalParentPathDist432 N M L hn cut center h x p
      have h2:=rawTopNativeSignedOrderedJetReadDistance432 N M L hn cut center h (endSigned x p) (rawTopPhysicalFaceRoute432 i j) r.1 hl
      simp [rawTopPhysicalFaceRoute432] at h2
      let a:=fun x:Site N.val=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)
      have ht:=dist_triangle (a x) (a (endSigned x p)) (a r.1.1)
      change dist (a x) (a r.1.1)≤_
      linarith
  unfold rawTopNativeSignedStoredSlot432
  split
  · exact hPath.trans (by linarith)
  · let y:=rawTopOrdinarySignedNativeSite432 N cut center h r.1.1
    have ht:=actualOldNativeParentStepDist432 L hn y (.inr (h.1 r.1.2))
    change dist (nativeCenteredParent (m:=M.val) L y) (nativeCenteredParent (m:=M.val) L (retreat y (h.1 r.1.2)))≤1 at ht
    have he:=dist_triangle (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (nativeCenteredParent (m:=M.val) L y) (nativeCenteredParent (m:=M.val) L (retreat y (h.1 r.1.2)))
    change dist _ (nativeCenteredParent (m:=M.val) L (retreat y (h.1 r.1.2)))≤_
    dsimp [y] at ht he ⊢
    linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedOrderedJetReadDistance432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedCovPolarSupportDistance432
