import ActualRestoredGroupedPriorFlagZeroJan02
import ActualOldFinalOutputFlagPredicateRead432
import ActualOldEmittedPriorRoleBank432

/-! Literal previous-final-guard adapter for the original restored q.
The selected flagged roster itself generates D; it is not supplied
as an arbitrary union witness. Native source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section

variable {N:ℕ+}{n:ℕ}[NeZero n]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {F B C K0:Type}[Fintype F][Fintype B][Fintype C][Fintype K0]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (R:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=C)(K:=K0))
variable {Label Mark:Type}[Fintype Label][DecidableEq Label]
  [Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
local notation "Basis" => Finset Out
local notation "Activity" => ActualIntegratedFullActivity
  (Site:=NativeSite N.val)(ExtLabel:=Mark)(Out:=Out)

variable (Γ0:Label→Activity)

/-- The previous final fixed-output predicate is applied exactly
once, to its actual completed but not-yet-final-guarded leaves. -/
def actualHistoricalGuardedActivitiesJan02(l:Label):Activity:=
  actualOldFinalOutputFlagGuard432 R (Γ0 l)

local notation "Γ" => actualHistoricalGuardedActivitiesJan02 R Γ0

/-- Literal flags of one actual restored packing: original
selected FLAGGED factors only. Omitted regular tuples have
empty D and cannot generate an assigned flag. -/
def actualHistoricalRestoredFlagsJan02(L:Finset Label):Finset (NativeSite N.val):=
  (actualSelectedFlaggedRoster (actualFullActivityShape Γ) L).biUnion
    (fun l=>(Γ l).D)

theorem actualHistoricalRestoredFlagValueZeroJan02(l:Label)
    (h:actualOutputBadSites R∩(Γ l).X≠(Γ l).D):
    (Γ l).value=0:=by
  change actualOutputBadSites R∩(Γ0 l).X≠(Γ0 l).D at h
  exact actualOldFinalOutputFlagGuard_zero432 R (Γ0 l) h

theorem actualHistoricalRestoredMissingFlagZeroJan02 {H:ℕ}
    (L:Finset Label)(odd:Mark→Bool)
    (mult:actualFullOmittedRegular Γ L (H:=H)→ℕ)
    (d:NativeSite N.val)
    (hd:d∈actualHistoricalRestoredFlagsJan02 R Γ0 L)
    (hbad:d∉actualOutputBadSites R):
    actualFullRestoredPackingBank Γ L odd mult=(fun _=>0):=by
  classical
  apply actualFullRestoredPackingMissingFlagZeroJan02 Γ L odd mult
    (actualOutputBadSites R) (actualHistoricalRestoredFlagsJan02 R Γ0 L) d hd hbad
  · intro x hx
    exact Finset.mem_biUnion.mp hx
  · intro l h
    exact actualHistoricalRestoredFlagValueZeroJan02 R Γ0 l h

variable {Q E K PriorRead:Type}[DecidableEq E][DecidableEq K]
variable (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))

/-- A fixed genuine q whose complete original signed record
is this restored packing. The emitted label's flag key must
be its actual D, not a union of flags from DIFFERENT q with
potentially different K labels. hRaw is the literal previous
emitter's coefficient equation, not a fresh upper bound. The
factor pref allows the original signed scalar divisor if
the emitter stores it outside its full bank. -/
theorem actualHistoricalRestoredQMissingFlagZeroJan02 {H:ℕ}
    (q:Q)(L:Finset Label)(odd:Mark→Bool)
    (mult:actualFullOmittedRegular Γ L (H:=H)→ℕ)
    (I:Finset Mark)(A:Basis)(pref:ℂ)
    (hRaw:P.raw q I A=pref*actualOutputCoefficient A
      (actualFullRestoredPackingBank Γ L odd mult I))
    (d:NativeSite N.val)
    (hd:d∈actualHistoricalRestoredFlagsJan02 R Γ0 L)
    (hbad:d∉actualOutputBadSites R):
    P.raw q I A=0:=by
  rw [hRaw,actualHistoricalRestoredMissingFlagZeroJan02 R Γ0 L odd mult d hd hbad]
  simp

/-- Literal previous single flagged-leaf emission (when the
actual q syntax has this separate reset/one-leaf case).
It uses the same final predicate, never a second guard. -/
theorem actualHistoricalSingleFlagQMissingZeroJan02
    (q:Q)(l:Label)(I:Finset Mark)(A:Basis)(pref:ℂ)
    (hRaw:P.raw q I A=pref*actualOutputCoefficient A ((Γ l).bank I))
    (d:NativeSite N.val)(hd:d∈(Γ l).D)
    (hbad:d∉actualOutputBadSites R):
    P.raw q I A=0:=by
  have hf:actualOutputBadSites R∩(Γ l).X≠(Γ l).D:=by
    intro he
    exact hbad (Finset.mem_inter.mp (he.symm ▸ hd)).1
  have hz:=actualHistoricalRestoredFlagValueZeroJan02 R Γ0 l hf
  rw [hRaw]
  simp [ActualIntegratedFullActivity.bank,hz]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalRestoredQMissingFlagZeroJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalSingleFlagQMissingZeroJan02
