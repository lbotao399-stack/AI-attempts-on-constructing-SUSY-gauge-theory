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

end
