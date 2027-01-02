import Step05ActualNativeSignedLiftedPullback432
import Step05ActualNativeJointGram432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}
local instance signedLinearBasisN:NeZero N.val:=⟨N.ne_zero⟩
local instance signedLinearBasisM:NeZero M.val:=⟨M.ne_zero⟩
local instance signedLinearBasisDecEq:DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _
theorem rawTopNativeJointFineBasisInl432(q:RawTopNativePhysicalJetSlot432 N.val):
    rawTopOriginalJointFine432 N M (Pi.single (.inl q) 1)=rawTopNativePhysicalJetBasis432 q:=by
  classical
  funext e c
  simp [rawTopOriginalJointFine432,rawTopNativePhysicalJetBasis432,Pi.single_apply]
theorem rawTopNativeJointFineBasisInr432(q:Site M.val×Fin 3):
    rawTopOriginalJointFine432 N M (Pi.single (.inr q) 1)=0:=by
  classical
  funext e c
  simp [rawTopOriginalJointFine432,Pi.single_apply]

theorem rawTopNativeSignedBasisLiftRead432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)
    (q:RawTopNativeLiftedJetSlot432):
    let v:=rawTopNativeSignedLiftInverseSlot432 cut center h q
    rawTopOrdinarySignedPotential432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
      (rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 q))=
      (if h.2 v.1.2 then 1 else -1:ℝ) • rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 v):=by
  classical
  intro v
  let E:=rawTopNativeSignedStoredSlotEquiv432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
  have hv:E (rawTopNativePeriodizeLiftJet432 (n:=N.val) v)=rawTopNativePeriodizeLiftJet432 q:=
    rawTopNativeSignedLiftInverseSlotRead432 (N:=N) cut center h q
  funext e c
  rw [rawTopNativeSignedBasisSlotRead432 N _ _ h (rawTopNativePeriodizeLiftJet432 q) (e,c)]
  have hEq:rawTopNativeSignedStoredSlot432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h (e,c)=
      rawTopNativePeriodizeLiftJet432 q↔(e,c)=rawTopNativePeriodizeLiftJet432 (n:=N.val) v:=by
    change E (e,c)=_↔_
    rw [←hv]
    exact E.injective.eq_iff
  by_cases hq:(e,c)=rawTopNativePeriodizeLiftJet432 (n:=N.val) v
  · have he:e.2=v.1.2:=congrArg (fun z:RawTopNativePhysicalJetSlot432 N.val=>z.1.2) hq
    have hv':rawTopNativeSignedStoredSlot432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h (rawTopNativePeriodizeLiftJet432 v)=rawTopNativePeriodizeLiftJet432 q:=hv
    simp [hq,hv',he,rawTopNativePhysicalJetBasis432,Pi.smul_apply,smul_eq_mul]
  · have hn:¬rawTopNativeSignedStoredSlot432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h (e,c)=rawTopNativePeriodizeLiftJet432 q:=fun hh=>hq (hEq.mp hh)
    simp [hq,hn,rawTopNativePhysicalJetBasis432,Pi.smul_apply,smul_eq_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineBasisInl432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineBasisInr432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedBasisLiftRead432
