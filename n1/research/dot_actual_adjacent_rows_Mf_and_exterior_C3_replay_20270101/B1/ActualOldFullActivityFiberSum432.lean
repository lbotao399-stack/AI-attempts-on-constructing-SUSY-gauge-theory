import ActualOldFullBankOrderedProdFiniteFiber432

/-! Compress a complete finite ORIGINAL local activity fiber
only with actual common X,D and ordered markedInput roster.
This preserves mark occurrence count, not just mark union.
Numerical local values are summed AFTER each actual outer
completion. The actual original shape and bank semantics
then give exact tuple-local finite multilinearity. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {Site ExtLabel Out T:Type}[DecidableEq Site]
  [LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out][Fintype T]
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=ExtLabel)(Out:=Out)
variable (A:Activity)(Γ:T→Activity)
variable (hX:∀t,(Γ t).X=A.X)(hD:∀t,(Γ t).D=A.D)
variable (hMark:∀t,(Γ t).markedInput=A.markedInput)

def actualOldFullActivityFiberSum432:Activity:=
  {A with value:=∑t:T,(Γ t).value}

theorem actualOldFullActivityFiberLabels432(t:T):
    (Γ t).labels=(actualOldFullActivityFiberSum432 A Γ).labels:=by
  unfold ActualIntegratedFullActivity.labels actualOldFullActivityFiberSum432
  rw [hMark]

theorem actualOldFullActivityFiberBank432(I:Finset ExtLabel):
    (actualOldFullActivityFiberSum432 A Γ).bank I=∑t:T,(Γ t).bank I:=by
  classical
  unfold ActualIntegratedFullActivity.bank
  simp_rw [actualOldFullActivityFiberLabels432 A Γ hMark]
  by_cases h:I=(actualOldFullActivityFiberSum432 A Γ).labels
  · simp [h,actualOldFullActivityFiberSum432]
  · simp [h]

theorem actualOldFullActivityFiberShape432(t:T):
    (Γ t).X=(actualOldFullActivityFiberSum432 A Γ).X ∧
      (Γ t).D=(actualOldFullActivityFiberSum432 A Γ).D ∧
      (Γ t).markedInput.length=(actualOldFullActivityFiberSum432 A Γ).markedInput.length:=
  ⟨hX t,hD t,congrArg List.length (hMark t)⟩

end
end Step17Source.Occupied.Marked
