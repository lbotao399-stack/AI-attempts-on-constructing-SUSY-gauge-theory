import ActualOldNativeStraightMode432
import ActualOldNativePotentialModes432
import ActualOldUncutPhysicalOneAliasTransferCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeStraightLinearSum432 {I:Type*}[Fintype I]
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (A:I→Site N.val→Fin 4×Fin 3→ℂ)(y:Site M.val)(i:Fin 4)(c:Fin 3):
    actualOldNativeStraightLinear432 step hNM (fun x j=>∑a,A a x j) y i c=
      ∑a,actualOldNativeStraightLinear432 step hNM (A a) y i c:=by
  unfold actualOldNativeStraightLinear432
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Fin step.L))) (t:=(Finset.univ:Finset I))]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (ActualA0NativeOrderedDraw432 step.L step.J)))
    (t:=(Finset.univ:Finset I))]
theorem actualOldNativeStraightPotentialExpansion432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hodd:step.L%2=1)
    (A:Site N.val→Fin 4×Fin 3→ℂ)(y:Site M.val)(i:Fin 4)(c:Fin 3):
    actualOldNativeStraightLinear432 step hNM A y i c=
      ∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldNativeDFT432 M a y*
        actualOldCenteredStraightAliasAmp432 step a l
          (actualOldNativeFinePotentialAmp432 step.L step.hL hNM A a l) i c:=by
  let V:=actualOldNativeFinePotentialAmp432 step.L step.hL hNM A
  let m:=fun (a:HistAlias M.val)(l:HistAlias step.L)=>
    actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l
  have hA:A=fun x i=>∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldNativePeriodicWave432 (m a l) x*V a l i:=by
    funext x i;exact actualOldNativeFinePotentialModeExpansion432 step.L step.hL hNM hodd A x i
  nth_rw 1 [hA]
  rw [actualOldNativeStraightLinearSum432]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualOldNativeStraightLinearSum432]
  apply Finset.sum_congr rfl
  intro l _
  exact actualOldNativeStraightLinearWave432 step hNM a l (V a l) y i c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStraightPotentialExpansion432
