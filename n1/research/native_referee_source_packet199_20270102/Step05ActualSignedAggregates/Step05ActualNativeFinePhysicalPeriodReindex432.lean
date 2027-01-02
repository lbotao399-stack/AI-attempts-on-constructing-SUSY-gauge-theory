import Step05ActualNativeFineP3P4PhysicalLimit432
import Step05ActualNativePhysicalInputAndPeriodCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Topology
open Filter
theorem rawTopNativeFinePhysicalPeriodReindex432(step:ActualOrdinaryHistoryStep)(F:ℕ+→ℝ)
    (hF:CauchySeq (fun n:ℕ=>F ⟨n+1,Nat.succ_pos n⟩)):
    CauchySeq (fun n:ℕ=>F (rawTopNativeExpandFine432 step n)):=by
  let g:=fun n:ℕ=>step.L*(n+1)-1
  have hg:Tendsto g atTop atTop:=by
    apply tendsto_atTop_atTop_of_monotone
    · intro a b hab
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_left step.L (Nat.succ_le_succ hab)) _
    · intro a
      refine ⟨a,?_⟩
      unfold g
      have h:1≤step.L:=step.hL
      have hh:=Nat.mul_le_mul_right (a+1) h
      simp only [one_mul] at hh
      omega
  have h:=hF.tendsto_limUnder.comp hg
  apply Tendsto.cauchySeq (x:=limUnder atTop fun n:ℕ=>F ⟨n+1,Nat.succ_pos n⟩)
  refine Tendsto.congr' (Eventually.of_forall (fun n=>?_)) h
  change F ⟨g n+1,Nat.succ_pos (g n)⟩=F (rawTopNativeExpandFine432 step n)
  apply congrArg F
  apply Subtype.ext
  change step.L*(n+1)-1+1=step.L*(n+1)
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt step.hL) (Nat.succ_ne_zero n)))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFinePhysicalPeriodReindex432
