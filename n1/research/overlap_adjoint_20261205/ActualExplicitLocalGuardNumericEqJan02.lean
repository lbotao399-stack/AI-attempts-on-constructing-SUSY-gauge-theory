import ActualOldOccupiedPhysicalGuardedPrior432
import ActualExplicitOwnerSelectionTraceJan02

/-! Original actual local guarded previous-entry equality. Two
full outside completions on the SAME actual rebound Used chart
have equal local E/K evaluations when their literal numerical guard
fields agree. No equality of other global role data is required.
Source-only native dependency replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}{I RR E K Optional Mark Q PriorRead:Type}
  [Fintype I][DecidableEq I][Fintype RR][Fintype E][DecidableEq E]
  [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (R S:ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K))
variable (tIn:ℝ)(χhard χint:Link N.val→ℝ)
variable (rm:∀c z,R.remote c=true→
    actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0→
      actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.ESupport c)=true∧
      actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z=1)
variable (sm:∀c z,S.remote c=true→
    actualOldOccupiedIntProduct432 A χint (S.Eint c) z≠0→
      actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (S.ESupport c)=true∧
      actualOldOccupiedHardProduct432 A χhard (S.Ehard c) z=1)
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
    (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))

/-- No term uses the other completed E copies' guard fields.
The previous actual emitted role is the same physical source
on the same rawNative field. Actual remote and proof fields
remain valid in both original selected completion records. -/
theorem actualExplicitLocalGuardENumericEqJan02(c:Copy)
    (hs:R.ESupport c=S.ESupport c)(hh:R.Ehard c=S.Ehard c)
    (hi:R.Eint c=S.Eint c)(hv:R.variant c=S.variant c)
    (J:Finset Mark)(z:A.used→ℝ):
    (actualOldOccupiedPhysicalGuardedPrior432 A mult R tIn χhard χint rm P z).oldE c J=
      (actualOldOccupiedPhysicalGuardedPrior432 A mult S tIn χhard χint sm P z).oldE c J:=by
  simp only [actualOldOccupiedPhysicalGuardedPrior432,actualOldOccupiedGuardedPrior432,
    actualOldOccupiedPhysicalGuard432]
  rw [hs,hh,hi,hv]

/-- The original K flag set belongs to the actual previous role;
the current outside-good and hard protector only read this
same local support/flag/hard tuple. -/
theorem actualExplicitLocalGuardKNumericEqJan02(k:K)
    (hs:R.KSupport k=S.KSupport k)(hf:R.KFlags k=S.KFlags k)
    (hh:R.Khard k=S.Khard k)(J:Finset Mark)(z:A.used→ℝ):
    (actualOldOccupiedPhysicalGuardedPrior432 A mult R tIn χhard χint rm P z).oldK k J=
      (actualOldOccupiedPhysicalGuardedPrior432 A mult S tIn χhard χint sm P z).oldK k J:=by
  simp only [actualOldOccupiedPhysicalGuardedPrior432,actualOldOccupiedGuardedPrior432,
    actualOldOccupiedPhysicalGuard432]
  rw [hs,hf,hh]

/-- Equality of the new exact local guard label entails the
old numeric E evaluation, with no additional outside fields. -/
theorem actualExplicitLocalGuardETraceEqJan02(c:Copy)
    (raw orbitRaw orbitInt raw' orbitRaw' orbitInt':Finset (Link N.val))
    (args args':List (Link N.val))
    (h:ActualExplicitLocalGuardTraceJan02.E (R.ESupport c) (R.Ehard c) (R.Eint c)
      (R.remote c) (R.variant c) raw orbitRaw orbitInt args=
      ActualExplicitLocalGuardTraceJan02.E (S.ESupport c) (S.Ehard c) (S.Eint c)
      (S.remote c) (S.variant c) raw' orbitRaw' orbitInt' args')
    (J:Finset Mark)(z:A.used→ℝ):
    (actualOldOccupiedPhysicalGuardedPrior432 A mult R tIn χhard χint rm P z).oldE c J=
      (actualOldOccupiedPhysicalGuardedPrior432 A mult S tIn χhard χint sm P z).oldE c J:=by
  injection h with hs hh hi hr hv hraw horaw hoi hargs
  exact actualExplicitLocalGuardENumericEqJan02 A mult R S tIn χhard χint rm sm P c hs hh hi hv J z

theorem actualExplicitLocalGuardKTraceEqJan02(k:K)
    (h:ActualExplicitLocalGuardTraceJan02.K (R.KSupport k) (R.KFlags k) (R.Khard k)=
      ActualExplicitLocalGuardTraceJan02.K (S.KSupport k) (S.KFlags k) (S.Khard k))
    (J:Finset Mark)(z:A.used→ℝ):
    (actualOldOccupiedPhysicalGuardedPrior432 A mult R tIn χhard χint rm P z).oldK k J=
      (actualOldOccupiedPhysicalGuardedPrior432 A mult S tIn χhard χint sm P z).oldK k J:=by
  injection h with hs hf hh
  exact actualExplicitLocalGuardKNumericEqJan02 A mult R S tIn χhard χint rm sm P k hs hf hh J z

end
end Step17Source.Occupied.Marked
