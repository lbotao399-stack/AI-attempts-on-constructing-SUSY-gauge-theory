import ActualWickAugmentedGasSelection432
import ActualOccupiedIncomingRegularCopies432
import Mathlib.Tactic

/-! Reindexing only: the existing geometric route augmentation
can use the chronological occupied bank's original numbered
exponent type and original ratio labels. Route vertices sit
in the neutral optional-scalar role with unit value; their
numerical W coefficient remains the actual Wick assignment.
No second physical factor and no new selected seed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E Seed K S Rat:Type*}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq S][DecidableEq Rat]
variable (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset (S⊕Rat))(n:ℕ)
local notation "Copy" => ActualIncomingRegularCopy mult

def actualOldOptionalToRouted432 (n:ℕ): (S⊕Rat)↪((S⊕Fin n)⊕Rat) where
  toFun := fun o=>match o with | .inl s=>.inl (.inl s) | .inr r=>.inr r
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

def actualRoutedOptional432 : Finset ((S⊕Fin n)⊕Rat) :=
  O.map (actualOldOptionalToRouted432 (S:=S) (Rat:=Rat) n) ∪
    Finset.univ.image (fun i:Fin n=>Sum.inl (Sum.inr i))

def actualRouteOptionalReorder432:
    (((S⊕Rat)⊕Copy)⊕Fin n) ≃ (((S⊕Fin n)⊕Rat)⊕Copy) where
  toFun := fun x=>match x with
    | .inl (.inl (.inl s))=>.inl (.inl (.inl s))
    | .inl (.inl (.inr r))=>.inl (.inr r)
    | .inl (.inr q)=>.inr q
    | .inr i=>.inl (.inl (.inr i))
  invFun := fun x=>match x with
    | .inl (.inl (.inl s))=>.inl (.inl (.inl s))
    | .inl (.inl (.inr i))=>.inr i
    | .inl (.inr r)=>.inl (.inl (.inr r))
    | .inr q=>.inl (.inr q)
  left_inv := by intro x; rcases x with ((s|r)|q)|i <;> rfl
  right_inv := by intro x; rcases x with ((s|i)|r)|q <;> rfl

local notation "OldBank" => actualWickAugmentedBank
  (actualOccupiedSelectedBank mult Bset Kset O) n
local notation "NewBank" => actualOccupiedSelectedBank mult Bset Kset (actualRoutedOptional432 O n)

theorem actualRouteOptionalReorder_mem432 (x:(((S⊕Rat)⊕Copy)⊕Fin n)):
    x∈OldBank.optional ↔
      actualRouteOptionalReorder432 (S:=S) (Rat:=Rat) mult n x∈NewBank.optional := by
  classical
  rcases x with ((s|r)|q)|i <;>
    simp [actualWickAugmentedBank,actualOccupiedSelectedBank,
      actualRouteOptionalReorder432,actualRoutedOptional432,actualOldOptionalToRouted432,
      Finset.mem_map]

def actualRoutedFactorEquiv432:
    (Seed⊕(K⊕(((S⊕Rat)⊕Copy)⊕Fin n))) ≃
    (Seed⊕(K⊕(((S⊕Fin n)⊕Rat)⊕Copy))) :=
  Equiv.sumCongr (Equiv.refl Seed)
    (Equiv.sumCongr (Equiv.refl K) (actualRouteOptionalReorder432 (S:=S) (Rat:=Rat) mult n))

theorem actualRoutedFactorEquiv_mem432
    (x:Seed⊕(K⊕(((S⊕Rat)⊕Copy)⊕Fin n))):
    x∈actualGasSelectedBank OldBank ↔
      actualRoutedFactorEquiv432 (Seed:=Seed) (K:=K) (S:=S) (Rat:=Rat) mult n x∈
        actualGasSelectedBank NewBank := by
  classical
  rcases x with b|⟨k|o⟩
  · simp [actualGasSelectedBank,actualWickAugmentedBank,actualOccupiedSelectedBank,
      actualRoutedFactorEquiv432]
  · simp [actualGasSelectedBank,actualWickAugmentedBank,actualOccupiedSelectedBank,
      actualRoutedFactorEquiv432]
  · simpa [actualGasSelectedBank,actualRoutedFactorEquiv432] using
      actualRouteOptionalReorder_mem432 mult Bset Kset O n o

def actualRoutedSelectedKeyEquiv432:
    ActualSelectedGasKey OldBank ≃ ActualSelectedGasKey NewBank where
  toFun x:=⟨actualRoutedFactorEquiv432 (Seed:=Seed) (K:=K) (S:=S) (Rat:=Rat) mult n x.1,
    (actualRoutedFactorEquiv_mem432 mult Bset Kset O n x.1).mp x.2⟩
  invFun x:=⟨(actualRoutedFactorEquiv432 (Seed:=Seed) (K:=K) (S:=S) (Rat:=Rat) mult n).symm x.1,
    (actualRoutedFactorEquiv_mem432 mult Bset Kset O n _).mpr (by simpa using x.2)⟩
  left_inv x:=Subtype.ext (by simp)
  right_inv x:=Subtype.ext (by simp)

theorem actualRoutedSelectedKey_route432 (i:Fin n):
    (actualRoutedSelectedKeyEquiv432 mult Bset Kset O n
      (actualWickAugmentedRouteKey (actualOccupiedSelectedBank mult Bset Kset O) n i)).1=
      .inr (.inr (.inl (.inl (.inr i)))) := rfl

section ActualRoutedGeometry
open XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}(L:ℕ)(cutN:Paper.Lattice N)
variable (D:ActualSelectedGasKey OldBank→ActualOutputDecoratedRead N M)
local notation "Ekey" => actualRoutedSelectedKeyEquiv432 mult Bset Kset O n

def actualRoutedDecoratedRead432 (k:ActualSelectedGasKey NewBank):ActualOutputDecoratedRead N M:=
  D (Ekey.symm k)

theorem actualRoutedProjectedSupport432 (k:ActualSelectedGasKey OldBank):
    projectedDecoratedSupport N M L cutN
      (actualRoutedDecoratedRead432 mult Bset Kset O n D (Ekey k)) =
      projectedDecoratedSupport N M L cutN (D k) := by
  simp [actualRoutedDecoratedRead432]

def actualRoutedDecoratedGraphIso432 :
    actualProjectedDecoratedComponents N M L cutN D ≃g
      actualProjectedDecoratedComponents N M L cutN
        (actualRoutedDecoratedRead432 mult Bset Kset O n D) where
  toEquiv:=Ekey
  map_rel_iff':=by
    intro a b
    change (Ekey a≠Ekey b ∧ ¬Disjoint _ _) ↔ (a≠b ∧ ¬Disjoint _ _)
    rw [actualRoutedProjectedSupport432 mult Bset Kset O n L cutN D a,
      actualRoutedProjectedSupport432 mult Bset Kset O n L cutN D b]
    simp

theorem actualRoutedComponentMembership432 (v u:ActualSelectedGasKey OldBank):
    Ekey u∈actualSelectedGasComponent N M L cutN NewBank
      (actualRoutedDecoratedRead432 mult Bset Kset O n D) (Ekey v) ↔
    u∈actualSelectedGasComponent N M L cutN OldBank D v := by
  rw [actualSelectedGasComponent_mem,actualSelectedGasComponent_mem]
  exact (SimpleGraph.Iso.reachable_iff (φ:=actualRoutedDecoratedGraphIso432 mult Bset Kset O n L cutN D))

end ActualRoutedGeometry
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRoutedComponentMembership432
#print axioms Step17Source.Occupied.Marked.actualRoutedSelectedKeyEquiv432
#print axioms Step17Source.Occupied.Marked.actualRoutedSelectedKey_route432
