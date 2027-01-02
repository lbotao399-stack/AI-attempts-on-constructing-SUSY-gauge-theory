import Step05ActualNativeJointAllBasis432
import Step05ActualNativeLiftedBasisNoAlias432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N M:ℕ+)
local instance jointAllLiftN:NeZero N.val:=⟨N.ne_zero⟩
local instance jointAllLiftM:NeZero M.val:=⟨M.ne_zero⟩
abbrev RawTopNativeLiftedAllSlot432:=RawTopNativeLiftedJetSlot432⊕((LiftVector×Fin 3)⊕RawTopNativeLiftedJetSlot432)
def rawTopNativeLiftedAllCoordinate432(q:RawTopNativeLiftedAllSlot432):LiftVector:=
  match q with
  | .inl q=>q.1.1
  | .inr (.inl q)=>q.1
  | .inr (.inr q)=>q.1.1
def rawTopNativeJointAllPeriodize432(q:RawTopNativeLiftedAllSlot432):RawTopNativeJointAllSlot432 N M:=
  match q with
  | .inl q=>.inl (rawTopNativePeriodizeLiftJet432 (n:=N.val) q)
  | .inr (.inl q)=>.inr (.inl (rawTopNativePeriodizeLiftSite432 (n:=M.val) q.1,q.2))
  | .inr (.inr q)=>.inr (.inr (rawTopNativePeriodizeLiftJet432 (n:=M.val) q))
theorem rawTopNativeJointAllPeriodizeNoAlias432(P:ℕ)(hN:2*P<N.val)(hM:2*P<M.val)
    (q s:RawTopNativeLiftedAllSlot432)
    (hq:∀i,|rawTopNativeLiftedAllCoordinate432 q i|≤(P:ℤ))
    (hs:∀i,|rawTopNativeLiftedAllCoordinate432 s i|≤(P:ℤ)):
    rawTopNativeJointAllPeriodize432 N M q=rawTopNativeJointAllPeriodize432 N M s↔q=s:=by
  constructor
  · intro h
    rcases q with q|q <;> rcases s with s|s
    · congr 1
      exact (rawTopNativeLiftJetNoAlias432 P hN q s hq hs).mp (Sum.inl.inj h)
    · cases s <;> cases h
    · cases q <;> cases h
    · rcases q with q|q <;> rcases s with s|s
      · have hh:=Sum.inl.inj (Sum.inr.inj h)
        have h1:=rawTopNativeLiftSiteNoAlias432 P hM q.1 s.1 hq hs (congrArg Prod.fst hh)
        have h2:q.2=s.2:=congrArg (fun u:Site M.val×Fin 3=>u.2) hh
        rw [Prod.ext h1 h2]
      · cases h
      · cases h
      · congr 2
        exact (rawTopNativeLiftJetNoAlias432 P hM q s hq hs).mp (Sum.inr.inj (Sum.inr.inj h))
  · intro h;rw [h]
theorem rawTopNativeJointAllLiftedBasisRead432(P:ℕ)(hN:2*P<N.val)(hM:2*P<M.val)
    (q s:RawTopNativeLiftedAllSlot432)
    (hq:∀i,|rawTopNativeLiftedAllCoordinate432 q i|≤(P:ℤ))
    (hs:∀i,|rawTopNativeLiftedAllCoordinate432 s i|≤(P:ℤ)):
    rawTopNativeJointAllRead432 N M (rawTopNativeJointAllBasis432 N M (rawTopNativeJointAllPeriodize432 N M q))
      (rawTopNativeJointAllPeriodize432 N M s)=(if s=q then 1 else 0):=by
  classical
  unfold rawTopNativeJointAllBasis432
  rw [rawTopNativeJointAllReadPack432]
  simp [Pi.single_apply,rawTopNativeJointAllPeriodizeNoAlias432 N M P hN hM s q hs hq]
def rawTopNativeJointAllLiftedSubset432{k:ℕ}(q:Fin k→RawTopNativeLiftedAllSlot432)(S:Finset (Fin k)):RawTopActualJointAllInput432 N M:=
  ∑t∈S,rawTopNativeJointAllBasis432 N M (rawTopNativeJointAllPeriodize432 N M (q t))
theorem rawTopNativeJointAllLiftedSubsetRead432{k:ℕ}(P:ℕ)(hN:2*P<N.val)(hM:2*P<M.val)
    (q:Fin k→RawTopNativeLiftedAllSlot432)(S:Finset (Fin k))(s:RawTopNativeLiftedAllSlot432)
    (hq:∀t i,|rawTopNativeLiftedAllCoordinate432 (q t) i|≤(P:ℤ))
    (hs:∀i,|rawTopNativeLiftedAllCoordinate432 s i|≤(P:ℤ)):
    rawTopNativeJointAllRead432 N M (rawTopNativeJointAllLiftedSubset432 N M q S)
      (rawTopNativeJointAllPeriodize432 N M s)=∑t∈S,(if s=q t then 1 else 0):=by
  classical
  change (rawTopNativeJointAllReadCLM432 N M (∑t∈S,rawTopNativeJointAllBasis432 N M (rawTopNativeJointAllPeriodize432 N M (q t)))) _=_
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  exact rawTopNativeJointAllLiftedBasisRead432 N M P hN hM (q t) s (hq t) hs
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllPeriodizeNoAlias432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllLiftedBasisRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllLiftedSubsetRead432
