import ActualOrdinaryRegularDualColumnSymbol432
noncomputable section
namespace Step17Source.Occupied.HardTwo
def actualOldBarePoleSplit432:ActualDiagonalPoleSplit where
  s:=histDelta
  b:=fun _=>1
  a:=fun _ _=>1
  rem:=fun _ _=>0
def actualOldDiagonalHistory432 (steps:List ActualOrdinaryHistoryStep):ActualDiagonalPoleSplit:=
  steps.foldl actualOrdinaryPoleStep actualOldBarePoleSplit432
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistory432
