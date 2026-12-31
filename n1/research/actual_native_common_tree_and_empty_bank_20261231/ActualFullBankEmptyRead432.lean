import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Literal finite product and empty-read definitions extracted from
ActualEvaluatedMarkedExteriorBank432 and ActualChronologicalConnectedFullBank432.
This isolates the finite combinatorial leaf, not an import/replay of the full
chronological integration supplier. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext"  =>  ExteriorAlgebra ℂ (O→₀ℂ)
def actualExternalCrossCount (odd:E→Bool) (I J:Finset E):ℕ:=
  ∑ i ∈ I, ∑ j ∈ J, if (odd i && odd j) then 1 + (if j < i then 1 else 0) else 0

def actualExternalProductSign (odd:E→Bool) (I J:Finset E):ℂ:=
  (-1:ℂ)^(actualExternalCrossCount odd I J)

def actualEvaluatedExternalProduct (odd:E→Bool) (F G:Finset E→Ext) (S:Finset E):Ext:=
  ∑I:Finset E,∑J:Finset E,
    if Disjoint I J ∧ I∪J=S then actualExternalProductSign odd I J • (F I*G J) else 0

end Step17Source.Occupied.HardTwo
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {ExtLabel Out:Type}[LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
abbrev CoeffExt :=ExteriorAlgebra ℂ (Out→₀ℂ)
abbrev ExternalBank :=Finset ExtLabel→CoeffExt (Out := Out)

def actualFullBankUnit: ExternalBank (ExtLabel := ExtLabel) (Out := Out) :=fun I => if I=∅ then 1 else 0

def actualFullBankOrderedProd (odd:ExtLabel→Bool):
    List (ExternalBank (ExtLabel := ExtLabel) (Out := Out))→ ExternalBank (ExtLabel := ExtLabel) (Out := Out)
  | [] => actualFullBankUnit
  | A::rest => actualEvaluatedExternalProduct (E:=ExtLabel) (O:=Out) odd A (actualFullBankOrderedProd odd rest)


theorem actualEvaluatedExternalProduct_empty (odd:ExtLabel→Bool)
    (F G: ExternalBank (ExtLabel := ExtLabel) (Out := Out)) :
    actualEvaluatedExternalProduct (E:=ExtLabel) (O:=Out) odd F G ∅=F ∅*G ∅ := by
  classical
  unfold actualEvaluatedExternalProduct
  rw [Finset.sum_eq_single (∅ : Finset ExtLabel)]
  · rw [Finset.sum_eq_single (∅ : Finset ExtLabel)]
    · simp [actualExternalProductSign,actualExternalCrossCount]
    · intro J _ hj
      simp [Finset.union_eq_empty,hj]
    · simp
  · intro I _ hi
    apply Finset.sum_eq_zero
    intro J _
    simp [Finset.union_eq_empty,hi]
  · simp
theorem actualFullBankOrderedProd_empty (odd:ExtLabel→Bool)
    (l:List (ExternalBank (ExtLabel := ExtLabel) (Out := Out))) :
    actualFullBankOrderedProd odd l ∅=(l.map fun B => B ∅).prod := by
  induction l with
  | nil => simp [actualFullBankOrderedProd,actualFullBankUnit]
  | cons A l ih =>
    rw [actualFullBankOrderedProd,actualEvaluatedExternalProduct_empty,ih]
    rfl
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualEvaluatedExternalProduct_empty
#print axioms Step17Source.Occupied.Marked.actualFullBankOrderedProd_empty
