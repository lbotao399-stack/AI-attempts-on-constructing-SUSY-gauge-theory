import B7ActualOldWholeSitePotentialDecode432

/-! Numerical original send/accept determines unique involutive
partner on all true paired positions before geometric ordinal
canonicalization. Open positions have none. This is a property
of the original generated match, not a new owner predicate.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (W:ActualOldResolvedWick432 N M Read)
local notation "O"=>actualOldResolvedOpen432 W
local notation "C"=>actualOldResolvedPair432 W
variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))
variable (d:ActualPhysicalAssignment key O.bank C.bank)
variable (m:ActualOldGeometricDecodedMatching432 key d)

def actualOldPhysicalPairPartner432(i:Fin k):Option (Fin k):=
  match h:d i with
  | .inl _=>none
  | .inr (.inl q)=>some q.1
  | .inr (.inr u)=>some (Classical.choose (m.acceptSender i (by cases u;exact h)))

theorem actualOldPhysicalPartnerSend432(i j:Fin k)
    (p:C.bank.Path (key i) (key j))(h:d i=.inr (.inl ⟨j,p⟩)):
    actualOldPhysicalPairPartner432 W key d m i=some j ∧
    actualOldPhysicalPairPartner432 W key d m j=some i ∧ i≠j:=by
  classical
  have hj := (m.sendAccept i j p h).2
  let i':=Classical.choose (m.acceptSender j hj)
  let p':=Classical.choose (Classical.choose_spec (m.acceptSender j hj))
  have hd':d i'=.inr (.inl ⟨j,p'⟩):=
    Classical.choose_spec (Classical.choose_spec (m.acceptSender j hj))
  have hi:i'=i:=m.uniqueSender j i' i p' p hd' h
  refine ⟨?_,?_,(m.sendAccept i j p h).1⟩
  · simp [actualOldPhysicalPairPartner432,h]
  · simpa [actualOldPhysicalPairPartner432,hj,i'] using congrArg some hi

theorem actualOldPhysicalPartnerReciprocal432(i j:Fin k)
    (h:actualOldPhysicalPairPartner432 W key d m i=some j):
    actualOldPhysicalPairPartner432 W key d m j=some i ∧ i≠j:=by
  classical
  cases hd:d i with
  | inl q=>simp [actualOldPhysicalPairPartner432,hd] at h
  | inr q=>
    cases q with
    | inl q=>
      have hj:q.1=j:=by simpa [actualOldPhysicalPairPartner432,hd] using h
      subst j
      exact (actualOldPhysicalPartnerSend432 W key d m i q.1 q.2 hd).2
    | inr u=>
      cases u
      let j':=Classical.choose (m.acceptSender i hd)
      let p':=Classical.choose (Classical.choose_spec (m.acceptSender i hd))
      have hsend:d j'=.inr (.inl ⟨i,p'⟩):=
        Classical.choose_spec (Classical.choose_spec (m.acceptSender i hd))
      have hEq:j'=j:=by simpa [actualOldPhysicalPairPartner432,hd,j'] using h
      subst j
      have hs:=actualOldPhysicalPartnerSend432 W key d m j' i p' hsend
      exact ⟨hs.1,hs.2.2.symm⟩

end
end Step17Source.Occupied.Marked
