import ActualOldOrdinaryOriginalStationaryFaceRoster432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeAdditiveAxialCurl851
variable {N:ℕ}[NeZero N]
set_option maxHeartbeats 800000

theorem actualOldOrdinaryStationaryChainStemBound432 {p q:List Step}(t:Chain p q)(D:ℕ):
    actualOldOrdinaryOriginalOnlySwapChain432 t→p.length≤D→
      ∀h∈actualOldOrdinaryStationaryChainHits432 t,h.stem.length≤D:=by
  induction t with
  | nil p=>simp [actualOldOrdinaryStationaryChainHits432]
  | @cons p q r e t ih=>
    intro hs hp h hh
    have hq:q.length≤D:=by rw [←actualOldOrdinaryOriginalOnlySwapEditLength432 e hs.1];exact hp
    have ht:=ih hs.2 hq
    cases e with
    | swap a b s w=>
      simp only [actualOldOrdinaryStationaryChainHits432,actualOldOrdinaryStationaryEditHits432,List.mem_append,List.mem_singleton] at hh
      rcases hh with hh|hh
      · subst h;change a.length≤D;simp only [List.length_append,List.length_cons] at hp;omega
      · exact ht h hh
    | cancel a b s=>exact False.elim hs.1
    | insert a b s=>exact False.elim hs.1

theorem actualOldOrdinaryStationaryPaddingSumZero432(A:Cochain N)(x:Site N)(p:List Step):
    sumSigned A x (padding p)=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s with
    | inl i=>
      simpa [padding,reverseStep] using (actualLinearCancelPath432 A x [] (padding p) (.inl i)).trans (by simpa using ih x)
    | inr i=>exact ih x

theorem actualOldOrdinaryStationaryFaceListEval432(A:Cochain N)(x:Site N)(hs:List ActualOldOrdinaryStationarySwapHit432):
     ((hs.map actualOldOrdinaryStationarySwapFace432).map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum=
       (hs.map (actualOldOrdinaryStationarySwapHitValue432 A x)).sum:=by
  induction hs with
  | nil=>rfl
  | cons h hs ih=>simp only [List.map_cons,List.sum_cons,actualOldOrdinaryStationarySwapFaceValue432,ih]

theorem actualOldOrdinaryStationarySameLiftFaceRoster432(p q:List Step)(hLift:SameLift p q):
    ∃hs:List ActualOldOrdinaryStationaryFaceHit432,
      (∀(N:ℕ)[NeZero N](A:Cochain N)(x:Site N),sumSigned A x p-sumSigned A x q=(hs.map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum) ∧
      hs.length≤(p.length+2*q.length)^2 ∧
      (∀h∈hs,h.stem.length≤p.length+2*q.length+2 ∧ |h.sign|≤1):=by
  obtain ⟨t,ht,hc⟩:=actualOldOrdinaryOriginalPermOnlySwap432 _ _ (padding_perm p q hLift)
  have hp:(p++padding q).length≤p.length+2*q.length:=by rw [List.length_append];exact Nat.add_le_add_left (padding_length q) _
  refine ⟨(actualOldOrdinaryStationaryChainHits432 t).map actualOldOrdinaryStationarySwapFace432,?_,?_,?_⟩
  · intro N hN A x
    letI:=hN
    rw [actualOldOrdinaryStationaryFaceListEval432,←actualOldOrdinaryStationaryChainHitsEval432 A x t]
    simp [sumSigned_append,actualOldOrdinaryStationaryPaddingSumZero432]
  · rw [List.length_map,actualOldOrdinaryStationaryChainHitsCount432];exact hc.trans (Nat.pow_le_pow_left hp _)
  · intro h hh
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hh
    exact ⟨(actualOldOrdinaryStationarySwapFaceLength432 k).trans (Nat.add_le_add_right (actualOldOrdinaryStationaryChainStemBound432 t _ ht hp k hk) 2),actualOldOrdinaryStationarySwapFaceSign432 k⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryChainStemBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryPaddingSumZero432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryFaceListEval432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySameLiftFaceRoster432
