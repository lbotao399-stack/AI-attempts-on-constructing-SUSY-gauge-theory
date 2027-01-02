import ActualOldOccupiedGasBankCore432
namespace Step17Source.Occupied.HardTwo
noncomputable section
open scoped BigOperators
variable {E Seed K Optional:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
def actualOldNativeIncomingCopyKey432
    (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
    (e:E)(i:Fin (mult e)):
    ActualSelectedGasKey (actualOccupiedSelectedBank mult Bset Kset O):=
  ⟨.inr (.inr (.inr ⟨e,i⟩)),by
    classical
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨.inr ⟨e,i⟩,?_,rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨e,i⟩,Finset.mem_univ _,rfl⟩)⟩

theorem actualOldNativeIncomingCopyKeyVal432
    (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
    (e:E)(i:Fin (mult e)):
    (actualOldNativeIncomingCopyKey432 mult Bset Kset O e i).val=
      .inr (.inr (.inr ⟨e,i⟩)):=rfl

theorem actualOldNativeIncomingCopyNumerator432 (mult:E→ℕ)(a:E→ℂ):
    (∏i:ActualIncomingRegularCopy mult,a i.1)=∏e:E,(a e)^(mult e):=by
  rw [Fintype.prod_sigma]
  simp
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeIncomingCopyKeyVal432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeIncomingCopyNumerator432
