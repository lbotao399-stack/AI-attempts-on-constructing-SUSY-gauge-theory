import Step05ActualNativeOriginalA0StoredMatrixCore432
import OriginalActualReplicaParent851
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
/-- Division and remainder of the literal registered raw coordinate, across
the finite physical torus seam. The quotient is read in ZMod M, not in Nat. -/
theorem actualOldNativeWrappedDigit432 (L M u c:ℕ)(hL:0<L):
    (u%(L*M)+c)%L=(u+c)%L ∧
      (((u%(L*M)+c)/L:ℕ):ZMod M)=(((u+c)/L:ℕ):ZMod M):=by
  have he:u+c=(u%(L*M)+c)+L*(M*(u/(L*M))) := by
    rw [← Nat.mul_assoc]
    have h:=Nat.mod_add_div u (L*M)
    omega
  constructor
  · rw [he,Nat.add_mul_mod_self_left]
  · rw [he,Nat.add_mul_div_left _ _ hL]
    simp

theorem actualOldNativeDigitCarry432 (L u d:ℕ)(hL:0<L):
    (u+d)%L=(u%L+d)%L ∧
      (u+d)/L=u/L+(u%L+d)/L:=by
  have he:u+d=(u%L+d)+L*(u/L):=by
    have h:=Nat.mod_add_div u L
    omega
  constructor
  · rw [he,Nat.add_mul_mod_self_left]
  · rw [he,Nat.add_mul_div_left _ _ hL,Nat.add_comm]

variable {N M:ℕ+}
local instance storedAdvanceN:NeZero N.val:=⟨N.ne_zero⟩
local instance storedAdvanceM:NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeA0DigitCarry432(step:ActualOrdinaryHistoryStep)(x:Site N.val)(j:Fin 4):LiftVector:=
  fun k=>((((actualA0OriginalNativeRegisteredResidue432 step x k).val + (if j=k then 1 else 0))/step.L:ℕ):ℤ)
theorem actualOldNativeA0StoredDigitAdvance432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (x:Site N.val)(j k:Fin 4):
    (actualA0OriginalNativeRegisteredResidue432 step (advance x j) k).val =
      ((actualA0OriginalNativeRegisteredResidue432 step x k).val+(if j=k then 1 else 0))%step.L ∧
    actualA0OriginalNativeRegisteredParent432 (M:=M) step (advance x j) k =
      actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+
      (actualOldNativeA0DigitCarry432 step x j k:ZMod M.val):=by
  let d:ℕ:=if j=k then 1 else 0
  have hv:(coord (advance x j) k).val=((coord x k).val+d)%N.val:=by
    rw [coordAdvance]
    by_cases h:j=k
    · simp [h,d,Fin.val_add,Fin.val_one,Nat.add_mod_mod]
    · simp [h,d,Nat.mod_eq_of_lt ((coord x k).isLt)]
  have hv2:(coord (advance x j) k).val=((coord x k).val+d)%(step.L*M.val):=
    hv.trans (congrArg (fun m:ℕ=>((coord x k).val+d)%m) hn)
  let c:ℕ:=(step.L-1)/2
  have hw:=actualOldNativeWrappedDigit432 step.L M.val ((coord x k).val+d) c step.hL
  have hc:=actualOldNativeDigitCarry432 step.L ((coord x k).val+c) d step.hL
  have he:(coord x k).val+d+c=(coord x k).val+c+d:=by omega
  rw [he] at hw
  constructor
  · change ((coord (advance x j) k).val+c)%step.L=(((coord x k).val+c)%step.L+d)%step.L
    rw [hv2,hw.1,hc.1]
  · change ((((coord (advance x j) k).val+c)/step.L:ℕ):ZMod M.val)=
      ((((coord x k).val+c)/step.L:ℕ):ZMod M.val)+
      ((((((coord x k).val+c)%step.L+d)/step.L:ℕ):ℤ):ZMod M.val)
    rw [hv2,hw.2,hc.2]
    simp only [Int.cast_natCast,Nat.cast_add]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWrappedDigit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDigitCarry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredDigitAdvance432
