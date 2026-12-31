import ActualFirstRecordRootedBondReadBound432

/-! Actual complete protected MID predictor read roster: each of the
all-order left/right patch tests and ordered connector reads lies
on a genuine literal path from the actual left root. This is an
explicit read-path certificate, not a numerical nonzero set.
Finite path cap uses the same true lifted member/patch roster. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

/-- Actual maximum canonical member displacement and all-order
preliminary path lengths, not a nearest periodic representative. -/
def actualFirstRecordCanonicalMax432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):ℕ:=
  Finset.univ.sup (fun x:I=>(canonicalRoute (D.lift x)).length)
def actualFirstRecordPrelimMax432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):ℕ:=
  Finset.univ.sup (fun p:I×FrameOrder=>(actualOrderedLiftRoute p.2 (D.lift p.1)).length)

theorem actualFirstRecordCanonicalLen432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(x:I):
    (canonicalRoute (D.lift x)).length≤actualFirstRecordCanonicalMax432 D:=
  Finset.le_sup (f:=fun x:I=>(canonicalRoute (D.lift x)).length) (Finset.mem_univ x)
theorem actualFirstRecordPrelimLen432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (x:I)(σ:FrameOrder):
    (actualOrderedLiftRoute σ (D.lift x)).length≤actualFirstRecordPrelimMax432 D:=
  Finset.le_sup (f:=fun p:I×FrameOrder=>(actualOrderedLiftRoute p.2 (D.lift p.1)).length)
    (Finset.mem_univ (x,σ))

/-- Conservative actual fixed-first path cap. Includes true right
root connector L, canonical member prefix, all pair/prelim paths,
ordered sample connector L. At fixed original genuine patch geometry
all these maxima depend only on L,J, not period/held value. -/
def actualFirstRecordMIDReadPathCap432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):ℕ:=
  L+actualFirstRecordCanonicalMax432 D+actualFirstRecordPairMax432 D+
    actualFirstRecordPrelimMax432 D+L

/-- Native read at a left/right chosen patch root belongs to a true
path from that same patch root, with actual member prefix for pair
paths and the full chosen all-order preliminary test alternatives. -/
theorem actualFirstRecordPatchReadPath432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (root:Site N.val)(e:Link N.val)(he:e∈actualFrameAllOrderTestReads root D.lift):
    ∃p:List Step,e∈actualRouteReads root p ∧
      p.length≤actualFirstRecordCanonicalMax432 D+actualFirstRecordPairMax432 D+
        actualFirstRecordPrelimMax432 D:=by
  classical
  unfold actualFrameAllOrderTestReads at he
  rcases Finset.mem_union.mp he with he|he
  · unfold actualAllOrderPreliminaryReads at he
    obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp he
    obtain ⟨σ,_,hs⟩:=Finset.mem_biUnion.mp hx
    refine ⟨actualOrderedLiftRoute σ (D.lift x),List.mem_toFinset.mp hs,?_⟩
    have hh:=actualFirstRecordPrelimLen432 D x σ
    omega
  · unfold actualAllOrderPairReads at he
    obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp he
    obtain ⟨y,_,hy⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hy
    refine ⟨canonicalRoute (D.lift x)++actualOrderedLiftRoute o (D.lift y-D.lift x),?_,?_⟩
    · rw [routeReads_append]
      exact List.mem_append_right _ (List.mem_toFinset.mp ho)
    · rw [List.length_append]
      have h1:=actualFirstRecordCanonicalLen432 D x
      have h2:=actualFirstRecordPairLengthCap432 D x y o
      omega

/-- Entire actual selected predictor read bank, including all
potential negative tests. Each native stored link occurs on a
literal path from the actual left final root, with bounded length.
The right patch prefix is the real straight rootSpacing connector. -/
theorem actualFirstRecordCompleteMIDReadRootPath432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (e:Link N.val)(he:e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
    ∃p:List Step,e∈actualRouteReads D.rootL p ∧ p.length≤actualFirstRecordMIDReadPathCap432 D:=by
  classical
  unfold actualFirstProtectedCompleteMidReads432 at he
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · obtain ⟨p,hp,hlen⟩:=actualFirstRecordPatchReadPath432 D D.rootL e he
      refine ⟨p,hp,?_⟩
      unfold actualFirstRecordMIDReadPathCap432
      omega
    · obtain ⟨p,hp,hlen⟩:=actualFirstRecordPatchReadPath432 D D.rootR e he
      refine ⟨List.replicate L (.inl D.axis)++p,?_,?_⟩
      · rw [routeReads_append,D.rootSpacing]
        exact List.mem_append_right _ hp
      · simp only [List.length_append,List.length_replicate]
        unfold actualFirstRecordMIDReadPathCap432
        omega
  · obtain ⟨d,_,hd⟩:=Finset.mem_biUnion.mp he
    refine ⟨canonicalRoute (D.lift (D.member d))++List.replicate L (.inl D.axis),?_,?_⟩
    · rw [routeReads_append,D.memberLift]
      exact List.mem_append_right _ (List.mem_toFinset.mp hd)
    · simp only [List.length_append,List.length_replicate]
      have hh:=actualFirstRecordCanonicalLen432 D (D.member d)
      unfold actualFirstRecordMIDReadPathCap432
      omega

/-- Extract the actual positive stored predecessor as a true
native path prefix. This is the MID counterpart of the physical
raw hard read-prefix lemma. -/
theorem actualFirstNativeStoredReadPrefix432 {n:ℕ}[NeZero n]
    (root:Site n)(p:List Step)(e:Link n)(he:e∈actualRouteReads root p):
    ∃q:List Step,q.length≤p.length ∧ endSigned root q=e.1:=by
  induction p generalizing root with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with h|he
    · subst e
      cases s with
      | inl j=>exact ⟨[],by simp,rfl⟩
      | inr j=>exact ⟨[.inr j],by simp,rfl⟩
    · obtain ⟨q,hq,hend⟩:=ih (stepEnd root s) he
      exact ⟨s::q,by simpa using Nat.succ_le_succ hq,hend⟩

theorem actualFirstRecordCompleteMIDReadPrefix432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (e:Link N.val)(he:e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
    ∃q:List Step,q.length≤actualFirstRecordMIDReadPathCap432 D ∧ endSigned D.rootL q=e.1:=by
  obtain ⟨p,hp,hlen⟩:=actualFirstRecordCompleteMIDReadRootPath432 D e he
  obtain ⟨q,hq,hend⟩:=actualFirstNativeStoredReadPrefix432 D.rootL p e hp
  exact ⟨q,hq.trans hlen,hend⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordCompleteMIDReadRootPath432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordCompleteMIDReadPrefix432
