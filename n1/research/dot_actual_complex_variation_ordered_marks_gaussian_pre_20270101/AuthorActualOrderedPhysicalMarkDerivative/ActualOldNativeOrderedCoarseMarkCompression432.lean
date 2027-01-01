import ActualOldNativeSignedInputInsertion432
/-! Ordered physical coarse left-link marks are literal successive group
insertions. Compress their actual ordered product by the original compact
log on its genuine near-identity branch; no commuting-mark assumption.
The exact copied/signed CLM is then evaluated only at the initial base,
after compression (not incorrectly frozen across successive marks). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeOrderedInsertions432 (V:Config m):List (ActualFrameInput m)→Config m
  | []=>V
  | a::as=>actualOldNativeOrderedInsertions432 (actualOldPhysicalInsertedField432 V a) as

def actualOldNativeOrderedMarkProduct432(e:Link m):List (ActualFrameInput m)→SU2
  | []=>1
  | a::as=>actualOldNativeOrderedMarkProduct432 e as*actualFrameExpGroup (fun c=>a (e,c))

theorem actualOldNativeOrderedInsertionProduct432
    (V:Config m)(as:List (ActualFrameInput m))(e:Link m):
    actualOldNativeOrderedInsertions432 V as e=
      actualOldNativeOrderedMarkProduct432 e as*V e:=by
  induction as generalizing V with
  | nil=>simp [actualOldNativeOrderedInsertions432,actualOldNativeOrderedMarkProduct432]
  | cons a as ih=>
    rw [actualOldNativeOrderedInsertions432,ih,actualOldNativeOrderedMarkProduct432]
    simp [actualOldPhysicalInsertedField432,mul_assoc]

def actualOldNativeOrderedCompressedInput432(as:List (ActualFrameInput m)):ActualFrameInput m:=
  fun q=>actualOldCompactLogVector432 (actualOldNativeOrderedMarkProduct432 q.1 as) q.2

theorem actualOldNativeOrderedCompressedInsertion432
    (V:Config m)(as:List (ActualFrameInput m))
    (hsmall:∀e:Link m,chord (actualOldNativeOrderedMarkProduct432 e as)<2):
    actualOldNativeOrderedInsertions432 V as=
      actualOldPhysicalInsertedField432 V (actualOldNativeOrderedCompressedInput432 as):=by
  funext e
  rw [actualOldNativeOrderedInsertionProduct432]
  change _=actualFrameExpGroup (actualOldCompactLogVector432
      (actualOldNativeOrderedMarkProduct432 e as))*V e
  rw [actualOldCompactLogExp432 _ (hsmall e)]

theorem actualOldNativeSignedCopiedOrderedInsertion432(L:ℕ)(V:Config m)
    (h:ActualOldNativeAffineChannel432)(as:List (ActualFrameInput m))
    (hsmall:∀e:Link m,chord (actualOldNativeOrderedMarkProduct432 e as)<2):
    actualOldNativeAffineSignedField432
      (centeredReplica (n:=n) L (actualOldNativeOrderedInsertions432 V as)) h =
      actualOldPhysicalInsertedField432 (actualOldNativeAffineSignedField432
          (centeredReplica (n:=n) L V) h)
        (actualOldNativeSignedFrameInput432 (centeredReplica (n:=n) L V) h
          (actualOldNativeCenteredReplicaFrameInput432 (n:=n) L
            (actualOldNativeOrderedCompressedInput432 as))) :=by
  rw [actualOldNativeOrderedCompressedInsertion432 V as hsmall,
    actualOldNativeSignedCopiedInsertion432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedInsertionProduct432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedCompressedInsertion432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedOrderedInsertion432
