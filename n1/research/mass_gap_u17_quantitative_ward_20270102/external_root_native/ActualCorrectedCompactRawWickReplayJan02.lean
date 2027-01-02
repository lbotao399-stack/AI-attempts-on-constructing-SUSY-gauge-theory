import ActualCorrectedCompactPairReplayJan02
import ActualCorrectedHistoryCompactPriceReplayJan02
import ActualCorrectedGraphCompactPriceReplayJan02

/-! Actual raw Wick compact price replay on the corrected same
source X/Fsigma/W and original fixed wave; all positive products
are literal source definitions. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualColorLabelMajorantJan02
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
local notation "B"=>actualOldHistorySymCurrentB432 hs F cutF η K a rF Gin
local notation "B'"=>actualOldHistorySymCurrentB432 hs F' cutF η K a rF Gin'
local notation "A"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X cutF rX a
local notation "A'"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X' cutF rX a
local notation "E" z=>actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X F W cutF cutC η K a rX rF rC Gin z 0
local notation "E'" z=>actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X' F' W' cutF cutC η K a rX rF rC Gin' z 0
local notation "uS"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 S S')
local notation "uP"=>actualOldHistorySymmetricProjectionIso432 hs F F' cutF η K a rF rF 1
local notation "uH"=>actualOldHistorySymmetricProjectionIso432 (hs++[s]) W W' cutC η K a rC rC s.L
local notation "uA"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 A A')
local notation "uB"=>((ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP))
local notation "uE" z=>actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z 0 0
local notation "uZ" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z 0 0
local notation "uKT" z=>actualCorrectedSymKTBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z
local notation "uEp" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z
local notation "uEh" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z

variable (z:ℂ)
variable (pS:ActualColorLabelMajorantJan02 S)(qS:ActualColorLabelMajorantJan02 S')
variable (pP:ActualColorLabelMajorantJan02 P)(qP:ActualColorLabelMajorantJan02 P')
variable (pH:ActualColorLabelMajorantJan02 H)(qH:ActualColorLabelMajorantJan02 H')
variable (pG:ActualColorLabelMajorantJan02 Gin)(qG:ActualColorLabelMajorantJan02 Gin')
variable (pA:ActualColorLabelMajorantJan02 A)(qA:ActualColorLabelMajorantJan02 A')
variable (pE:ActualColorLabelMajorantJan02 (E z))(qE:ActualColorLabelMajorantJan02 (E' z))
variable (hS:PriceAgree uS pS qS)(hP:PriceAgree uP pP qP)(hH:PriceAgree uH pH qH)
variable (hG:PriceAgree uG pG qG)(hA:PriceAgree uA pA qA)(hE:PriceAgree (uE z) pE qE)
local notation "pB"=>(ActualColorLabelMajorantJan02.one.add
  (actualColorStationaryCMajorantJan02 Gin P pG pP))
local notation "qB"=>(ActualColorLabelMajorantJan02.one.add
  (actualColorStationaryCMajorantJan02 Gin' P' qG qP))
local notation "pZ"=>actualCompressionCountableInverseMajorantJan02 A (E z) pA pE
local notation "qZ"=>actualCompressionCountableInverseMajorantJan02 A' (E' z) qA qE
local notation "pKT"=>actualColorKTMajorantJan02 S H P B pS pP pB pH _ pZ z
local notation "qKT"=>actualColorKTMajorantJan02 S' H' P' B' qS qP qB qH _ qZ z
local notation "pRaw"=>actualCorrectedSymCompactRawWickPriceJan02
  hs s X F W cutF cutC η K a rX rF rC Gin z pS pP pH pG pA pE
local notation "qRaw"=>actualCorrectedSymCompactRawWickPriceJan02
  hs s X' F' W' cutF cutC η K a rX rF rC Gin' z qS qP qH qG qA qE

theorem actualCorrectedRawWickPriceReplayJan02 :
    PriceAgree (uEp z) pRaw.Ep qRaw.Ep ∧
      PriceAgree (uEh z) pRaw.Eh qRaw.Eh:=by
  have hB:PriceAgree uB pB qB:=priceAgree_add _ _ (priceAgree_refl one)
    (priceAgree_stationaryC uP uG hP hG)
  have hZ:PriceAgree (uZ z) pZ qZ:=priceAgree_compressionInverse uA (uE z) hA hE
  have hKT:PriceAgree (uKT z) pKT qKT:=priceAgree_KT uS uP uB uH (uZ z) hS hP hB hH hZ z
  exact ⟨priceAgree_particle uS (uKT z) hS hKT z,
    priceAgree_hole uS uB uH (uKT z) hS hB hH hKT z⟩

end
end Step17Source.Occupied.Marked
