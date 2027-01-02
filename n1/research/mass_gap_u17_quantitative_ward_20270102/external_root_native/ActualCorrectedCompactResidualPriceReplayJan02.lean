import ActualCorrectedCompactRawWickReplayJan02

/-! Actual corrected compression all-label *compact* price
replay, instantiated with both literal raw/flat bank formulas.
Source-only pending native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualColorLabelMajorantJan02
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F':Paper.GaugeField N)(W W':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "S"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "S'"=>actualOldHistoryCurrentS432 s X' cutF a rX
local notation "P"=>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "P'"=>actualOldHistorySymCurrentP0432 hs F' cutF η K a rF
local notation "H"=>actualOldHistorySymCurrentH432 hs s W cutC η K a rC
local notation "H'"=>actualOldHistorySymCurrentH432 hs s W' cutC η K a rC
local notation "A"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X cutF rX a
local notation "A'"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X' cutF rX a
local notation "Sf"=>actualOldHistoryCurrentS432 s (fun _=>1) cutF a rX
local notation "Pf"=>actualOldHistorySymCurrentP0432 hs (fun _=>1) cutF η K a rF
local notation "Hf"=>actualOldHistorySymCurrentH432 hs s (fun _=>1) cutC η K a rC
local notation "Af"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 (fun _=>1) cutF rX a
local notation "uS"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 S S')
local notation "uP"=>actualOldHistorySymmetricProjectionIso432 hs F F' cutF η K a rF rF 1
local notation "uH"=>actualOldHistorySymmetricProjectionIso432 (hs++[s]) W W' cutC η K a rC rC s.L
local notation "uA"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 A A')
local notation "uPf"=>actualOldHistorySymmetricProjectionIso432 hs (fun _=>1) (fun _=>1) cutF η K a rF rF 1
local notation "uHf"=>actualOldHistorySymmetricProjectionIso432 (hs++[s]) (fun _=>1) (fun _=>1) cutC η K a rC rC s.L
local notation "uE" z=>actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z 0 0

variable (z:ℂ)
variable (pS:ActualColorLabelMajorantJan02 S)(qS:ActualColorLabelMajorantJan02 S')
variable (pP:ActualColorLabelMajorantJan02 P)(qP:ActualColorLabelMajorantJan02 P')
variable (pH:ActualColorLabelMajorantJan02 H)(qH:ActualColorLabelMajorantJan02 H')
variable (pG:ActualColorLabelMajorantJan02 Gin)(qG:ActualColorLabelMajorantJan02 Gin')
variable (pA:ActualColorLabelMajorantJan02 A)(qA:ActualColorLabelMajorantJan02 A')
variable (pSf:ActualColorLabelMajorantJan02 Sf)(pPf:ActualColorLabelMajorantJan02 Pf)
variable (pHf:ActualColorLabelMajorantJan02 Hf)(pAf:ActualColorLabelMajorantJan02 Af)
variable (hS:PriceAgree uS pS qS)(hP:PriceAgree uP pP qP)(hH:PriceAgree uH pH qH)
variable (hG:PriceAgree uG pG qG)(hA:PriceAgree uA pA qA)
variable (hPf:PriceAgree uPf pPf pPf)(hHf:PriceAgree uHf pHf pHf)
local notation "pE"=>actualCorrectedSymCompactResidualPriceJan02 hs s X F W cutF cutC η K a rX rF rC Gin
  z pS pP pH pG pA pSf pPf pHf pAf (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))
local notation "qE"=>actualCorrectedSymCompactResidualPriceJan02 hs s X' F' W' cutF cutC η K a rX rF rC Gin'
  z qS qP qH qG qA pSf pPf pHf pAf (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))

theorem actualCorrectedCompactResidualPriceReplayJan02 :
    PriceAgree (uE z) pE qE:=by
  have hB:=priceAgree_add _ _ (priceAgree_refl one)
    (priceAgree_stationaryC uP uG hP hG)
  have hBf:=priceAgree_add _ _ (priceAgree_refl one)
    (priceAgree_stationaryC uPf (uG.scale 0 0) hPf (priceAgree_scale uG hG 0))
  exact actualCorrectedResidualCompactPairReplayJan02 hs s X X' F F' W W'
    cutF cutC η K a rX rF rC Gin Gin' uG z _ _ _ _
    (priceAgree_compressionProduct uS uP _ uH uA hS hP hB hH hA z 0)
    (priceAgree_compressionProduct _ uPf _ uHf _ (priceAgree_refl pSf) hPf hBf hHf
      (priceAgree_refl pAf) 0 0)

end
end Step17Source.Occupied.Marked
