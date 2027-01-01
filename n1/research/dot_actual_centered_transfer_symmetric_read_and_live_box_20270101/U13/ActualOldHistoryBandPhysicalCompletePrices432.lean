import ActualOldHistoryPhysicalAPColorPrice432

/-! Actual physical band transport/error complete positive
row and column estimates, with literal AP/adjoint receipts
discharged from the actual original Paper path. Analytic
same-history Fourier strip and scalar summability remain the
preceding geometric supplier. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (η K:ℝ)(hη:0<η)(hK:0<K)
variable (F:LiftVector→ℝ)(hF:∀z,0≤F z)
variable (hFourier:∀z α β,‖actualOldHistoryBandFourier432 hs z α β‖≤F z)
local notation "T"=>actualOldHistoryBandTransportBank432 hs U cut r stride a
local notation "E"=>actualOldHistoryBandErrorBank432 hs U cut η K r stride a
variable (BT BE:ℝ)
variable (hTS:Summable(actualOldHistoryTransportScalarPathPrice432 stride a F))
variable (hTB:(∑'p,actualOldHistoryTransportScalarPathPrice432 stride a F p)≤BT)
variable (hES:Summable(actualOldHistoryErrorScalarPathPrice432 stride a η K F))
variable (hEB:(∑'p,actualOldHistoryErrorScalarPathPrice432 stride a η K F p)≤BE)

theorem actualOldHistoryTransportPhysicalCompleteRowPrice432(i:SpinSite N)(c d:Fin 3):
    Summable(fun p:ActualOccupiedFourierPath=>∑j:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)∧
      (∑'p:ActualOccupiedFourierPath,∑j:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)≤BT:=
  actualOldHistoryTransportCompleteRowPrice432 hs U cut r stride a F hFourier i c d BT
    (fun x p=>actualOldHistoryPaperAPNorm432 cut x _)
    (fun x p=>actualOldHistoryPaperTransportEntryNorm432 U x _ c d) hTS hTB

theorem actualOldHistoryTransportPhysicalCompleteColumnPrice432(j:SpinSite N)(c d:Fin 3):
    Summable(fun p:ActualOccupiedFourierPath=>∑i:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)∧
      (∑'p:ActualOccupiedFourierPath,∑i:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)≤BT:=
  actualOldHistoryTransportCompleteColumnPrice432 hs U cut r stride a F hFourier j c d BT
    (fun x p=>actualOldHistoryPaperAPNorm432 cut x _)
    (fun x p=>actualOldHistoryPaperTransportEntryNorm432 U x _ c d) hTS hTB

theorem actualOldHistoryErrorPhysicalCompleteRowPrice432(i:SpinSite N)(c d:Fin 3):
    Summable(fun p:ActualOccupiedTwoBandPaths×Fin 4=>∑j:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)∧
      (∑'p:ActualOccupiedTwoBandPaths×Fin 4,∑j:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)≤BE:=
  actualOldHistoryErrorCompleteRowPrice432 hs U cut r stride a η K hη hK F hF hFourier i c d BE
    (fun x p=>actualOldHistoryPaperAPNorm432 cut x _) hES hEB

theorem actualOldHistoryErrorPhysicalCompleteColumnPrice432(j:SpinSite N)(c d:Fin 3):
    Summable(fun p:ActualOccupiedTwoBandPaths×Fin 4=>∑i:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)∧
      (∑'p:ActualOccupiedTwoBandPaths×Fin 4,∑i:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)≤BE:=
  actualOldHistoryErrorCompleteColumnPrice432 hs U cut r stride a η K hη hK F hF hFourier j c d BE
    (fun x p=>actualOldHistoryPaperAPNorm432 cut x _) hES hEB

end
end Step17Source.Occupied.Marked
