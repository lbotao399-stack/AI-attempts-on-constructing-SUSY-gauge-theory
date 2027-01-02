import ActualOldNativeSelectedOptionalFiber432
import ActualOldOrdinarySupportRecordCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{E Seed K Optional:Type}
 [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
def actualOldNativeOccupiedGammaCurrentOptionalRaw432
    (L:ℕ)(read:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)(u:ActualSelectedGasKey Bank):Finset Optional:=
  let key:O→ActualSelectedGasKey Bank:=actualOldNativeCurrentOptionalGasKey432 mult Bset Kset O
  let p:=(actualOrdinaryProjectedComponents read L).connectedComponentMk
  actualOldNativeSelectedOptionalFiber432 O key p (p u)
def actualOldNativeOccupiedGammaCurrentOptionalRawMem432
    (L:ℕ)(read:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)(u:ActualSelectedGasKey Bank):=
  let key:O→ActualSelectedGasKey Bank:=actualOldNativeCurrentOptionalGasKey432 mult Bset Kset O
  let p:=(actualOrdinaryProjectedComponents read L).connectedComponentMk
  actualOldNativeSelectedOptionalFiberMem432 O key p (p u)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOccupiedGammaCurrentOptionalRawMem432
