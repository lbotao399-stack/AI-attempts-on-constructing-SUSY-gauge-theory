import Step05ActualNativeActualPhysicalRootedTensors432
import Step05ActualNativeJointAllLiftedBasis432
import Step05ActualNativeFinePhysicalPeriodReindex432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance fineZeroExtN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance fineZeroExtM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance fineZeroExtDec(n:ℕ):DecidableEq (RawTopNativeJointAllSlot432 (NF n) (MC n)):=Classical.decEq _
theorem rawTopNativeFineZeroExtendCauchy432{k:ℕ}(R:ℕ→Type)[∀n,Fintype (R n)]
    (T:∀n:ℕ,R n→(Fin k→RawTopNativePhysicalJetSlot432 (NF n).val)→ℝ)(r:∀n:ℕ,R n)
    (q:Fin k→RawTopNativeLiftedAllSlot432)
    (hT:∀v:Fin k→RawTopNativeLiftedJetSlot432,CauchySeq (fun n:ℕ=>T n (r n)
      (fun j=>rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) (v j)))):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (T n) (r n) (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))):=by
  classical
  by_cases h:∀j:Fin k,∃v:RawTopNativeLiftedJetSlot432,q j=.inl v
  · choose v hv using h
    have he(n:ℕ):rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (T n) (r n) (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))=
      T n (r n) (fun j=>rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) (v j)):=by
      have hq:(fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))=
        rawTopNativeTensorSlotEmbed432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
          (fun j=>rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) (v j)):=by
        funext j
        rw [hv j]
        rfl
      rw [hq,rawTopNativeTensorZeroExtendRead432]
    rw [funext he]
    exact hT v
  · push_neg at h
    obtain ⟨j,hj⟩:=h
    have he(n:ℕ):rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (T n) (r n) (fun t=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q t))=0:=by
      apply rawTopNativeTensorZeroExtendOutside432
      intro hh
      obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hh
      have hj':rawTopNativeFineJointTensorEmbed432 (NF n) (MC n) (v j)=rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j):=congrFun hv j
      cases hq:q j with
      | inl a=>exact hj a hq
      | inr a=>
        rw [hq] at hj'
        cases a <;> cases hj'
    rw [funext he]
    exact cauchySeq_const 0
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineZeroExtendCauchy432
