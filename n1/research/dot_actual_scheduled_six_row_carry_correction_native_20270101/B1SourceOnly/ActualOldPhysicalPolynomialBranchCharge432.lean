import ActualOldPhysicalPolynomialBranchPhase432
import Mathlib.Data.ZMod.Basic

/-! Match the original physical complex quarter phase to the
same Z/4 signed exterior charge used by actual numbered O/C.
A homogeneous *lifted actual label* has every nonzero raw branch
of precisely its own charge, before any graph selection. -/
noncomputable section
open LatticeGap LatticeCharacter LatticeDag.Exchange OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
namespace OrderedIndex

def actualOldQuarterCharacter432(q:ZMod 4):ℂ:=Complex.I^q.val

theorem actualOldQuarterCharacterInjective432:
    Function.Injective actualOldQuarterCharacter432:=by
  intro p q h
  fin_cases p <;> fin_cases q <;>
    simp [actualOldQuarterCharacter432,Complex.I_sq,pow_succ] at h ⊢

theorem actualOldQuarterCharacterAdd432(p q:ZMod 4):
    actualOldQuarterCharacter432 (p+q)=actualOldQuarterCharacter432 p*actualOldQuarterCharacter432 q:=by
  fin_cases p <;> fin_cases q <;>
    norm_num [actualOldQuarterCharacter432,Complex.I_sq,pow_succ] <;> ring

variable {n:ℕ}[NeZero n]
def actualOldNativeRawCharge432(i:Slot n):ZMod 4:=
  if i.2.1.val<2 then 1 else -1

theorem actualOldNativeRawPhaseCharge432(i:Slot n):
    actualOldNativeSlotPhase432 i=actualOldQuarterCharacter432 (actualOldNativeRawCharge432 i):=by
  by_cases h:i.2.1.val<2 <;>
    simp [actualOldNativeSlotPhase432,spinPhase,actualOldNativeRawCharge432,
      actualOldQuarterCharacter432,h,Complex.I_sq,pow_succ]

theorem actualOldNativeRawWordPhaseCharge432(l:List (Slot n)):
    (l.map actualOldNativeSlotPhase432).prod=
      actualOldQuarterCharacter432 ((l.map actualOldNativeRawCharge432).sum):=by
  induction l with
  | nil=>simp [actualOldQuarterCharacter432]
  | cons i l ih=>
    simp [actualOldNativeRawPhaseCharge432,ih,actualOldQuarterCharacterAdd432]

theorem actualOldPhysicalPolynomialBranchCharge432(a:ℝ)(U:Config n)(x:Site n)
    (P:Raw)(q:ZMod 4)(h:rawQuarter P=actualOldQuarterCharacter432 q•P)
    (b:ActualOldPhysicalPolynomialBranch432 n)
    (hb:b∈actualOldPhysicalPolynomialBranches432 a U x P)(hn:b.2.1≠0):
    (b.2.2.map actualOldNativeRawCharge432).sum=q:=by
  apply actualOldQuarterCharacterInjective432
  rw [←actualOldNativeRawWordPhaseCharge432]
  exact actualOldPhysicalPolynomialBranchPhase432 a U x P _ h b hb hn

end OrderedIndex
