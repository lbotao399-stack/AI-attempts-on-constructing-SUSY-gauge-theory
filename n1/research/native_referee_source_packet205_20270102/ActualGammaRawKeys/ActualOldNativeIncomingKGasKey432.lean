import ActualOldOccupiedGasBankCore432
namespace Step17Source.Occupied.HardTwo
noncomputable section
variable {E Seed K Optional:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
def actualOldNativeIncomingKGasKey432
    (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)(q:Kset):
    ActualSelectedGasKey (actualOccupiedSelectedBank mult Bset Kset O):=by
  classical
  exact ⟨.inr (.inl q.val),Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.val,q.property,rfl⟩))⟩
theorem actualOldNativeIncomingKGasKeyVal432
    (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)(q:Kset):
    (actualOldNativeIncomingKGasKey432 mult Bset Kset O q).val=.inr (.inl q.val):=rfl
theorem actualOldNativeIncomingKGasKeyInj432
    (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional):
    Function.Injective (actualOldNativeIncomingKGasKey432 mult Bset Kset O):=by
  intro q q' h
  apply Subtype.ext
  exact Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeIncomingKGasKeyVal432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeIncomingKGasKeyInj432
