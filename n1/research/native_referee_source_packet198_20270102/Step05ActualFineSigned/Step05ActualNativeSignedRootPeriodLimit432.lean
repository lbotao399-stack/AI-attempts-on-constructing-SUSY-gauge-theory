import Step05ActualNativeSignedLiftedPullback432
import Step05ActualNativeFineP3P4PhysicalLimit432
import Step05ActualNativePriorQuarticActualFixedRootLimit432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter
theorem rawTopNativeSignedAverageFixedRootLimit432{k:ℕ}
    (T:∀n:ℕ,Site (n+1)→(Fin k→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432)
    (hT:∀v:Fin k→RawTopNativeLiftedJetSlot432,CauchySeq (fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      T n (rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (v j)))):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (T n) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j))):=by
  let v:=fun j=>rawTopNativeSignedLiftInverseSlot432 cut center h (q j)
  let C:ℝ:=(Fintype.card RawTopOrdinarySignedChannel432:ℝ)⁻¹
  let D:ℝ:=∏j:Fin k,(if h.2 (v j).1.2 then 1 else -1:ℝ)
  have he(n:ℕ):
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeSignedAverageRootTensor432 N (T n) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j)))=
      (letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩; C*(T n (rawTopNativePeriodizeLiftSite432 x)
        (fun j=>rawTopNativePeriodizeLiftJet432 (v j))*D)):=by
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    let E:=rawTopNativeSignedStoredSlotEquiv432 N (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h
    have hr(j:Fin k):E.symm (rawTopNativePeriodizeLiftJet432 (n:=N.val) (q j))=
        rawTopNativePeriodizeLiftJet432 (n:=N.val) (v j):=by
      apply E.injective
      rw [E.apply_symm_apply]
      exact (rawTopNativeSignedLiftInverseSlotRead432 (N:=N) cut center h (q j)).symm
    change C*(T n _ (fun j=>E.symm (rawTopNativePeriodizeLiftJet432 (q j)))*
      ∏j:Fin k,(if h.2 (E.symm (rawTopNativePeriodizeLiftJet432 (q j))).1.2 then 1 else -1:ℝ))=_
    simp_rw [hr]
    rfl
  simp_rw [he]
  apply rawTopNativeRealCauchyMul432
  · exact rawTopNativeRealCauchyConst432 C
  · apply rawTopNativeRealCauchyMul432
    · exact hT v
    · exact rawTopNativeRealCauchyConst432 D

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedAverageFixedRootLimit432
