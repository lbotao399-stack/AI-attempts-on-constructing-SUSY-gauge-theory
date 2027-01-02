import ActualOldNativeA0StoredDigitAdvance432
import ActualOldNativeA0OrderedFineDifferenceCap432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance seamN:NeZero N.val:=⟨N.ne_zero⟩
local instance seamM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeA0CarryOne432(step:ActualOrdinaryHistoryStep)(x:Site N.val)(j:Fin 4):
    actualOldNativeA0DigitCarry432 step x j=
      if (actualA0OriginalNativeRegisteredResidue432 step x j).val+1=step.L
        then Pi.single j 1 else 0:=by
  let r:=actualA0OriginalNativeRegisteredResidue432 step x
  funext k
  have hr:(r k).val<step.L:=(r k).isLt
  unfold actualOldNativeA0DigitCarry432
  change ((((r k).val+(if j=k then 1 else 0))/step.L:ℕ):ℤ) =
    (if (r j).val+1=step.L then Pi.single j (1:ℤ) else (0:LiftVector)) k
  by_cases hj:j=k
  · subst k
    by_cases h:(r j).val+1=step.L
    · simp [h,Nat.div_self step.hL]
    · have hh:(r j).val+1<step.L:=by omega
      simp [h,Nat.div_eq_of_lt hh]
  · have hk:k≠j:=Ne.symm hj
    by_cases h:(r j).val+1=step.L <;> simp [h,hj,hk,Nat.div_eq_of_lt hr,Pi.single_apply]
theorem actualOldNativeA0CenteredAdvanceLift432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (x:Site N.val)(j:Fin 4):
    actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)+Pi.single j 1=
      actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step (advance x j))+
        (step.L:ℤ) • actualOldNativeA0DigitCarry432 step x j:=by
  funext k
  let d:ℕ:=if j=k then 1 else 0
  let u:ℕ:=(actualA0OriginalNativeRegisteredResidue432 step x k).val+d
  let c:ℕ:=(step.L-1)/2
  have h:= (actualOldNativeA0StoredDigitAdvance432 step hn x j k).1
  have hm:((u%step.L:ℕ):ℤ)+(step.L:ℤ)*((u/step.L:ℕ):ℤ)=(u:ℤ):=by
    exact_mod_cast Nat.mod_add_div u step.L
  change ((actualA0OriginalNativeRegisteredResidue432 step x k).val:ℤ)-(c:ℤ)+
    (Pi.single j 1:LiftVector) k =
    ((actualA0OriginalNativeRegisteredResidue432 step (advance x j) k).val:ℤ)-(c:ℤ)+
      (step.L:ℤ)*((u/step.L:ℕ):ℤ)
  rw [h]
  have hd:(Pi.single j 1:LiftVector) k=(d:ℤ):=by
    by_cases hj:j=k
    · subst k; simp [d]
    · simp [d,hj,Ne.symm hj,Pi.single_apply]
  rw [hd]
  change ((actualA0OriginalNativeRegisteredResidue432 step x k).val:ℤ)-(c:ℤ)+(d:ℤ)=
    ((u%step.L:ℕ):ℤ)-(c:ℤ)+(step.L:ℤ)*((u/step.L:ℕ):ℤ)
  have hu:(u:ℤ)=(actualA0OriginalNativeRegisteredResidue432 step x k).val+(d:ℤ):=by simp [u]
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0CarryOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0CenteredAdvanceLift432
