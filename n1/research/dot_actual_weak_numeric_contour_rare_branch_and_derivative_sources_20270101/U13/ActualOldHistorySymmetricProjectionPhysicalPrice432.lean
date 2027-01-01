import ActualOldHistorySymmetricPositiveFullSign432
import ActualOldHistoryPhysicalProjectionCompletePrice432

/-! Direct actual chosen full symmetry extension positive
projection from the same physical base Fourier/cap path
source at every signed pulled field and corresponding cut.
The base sign series precedes the symmetry average.
Original actual Pin and realForm entry receipts explicit.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountableColorPath
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (η K:ℝ)(hη:0<η)(hK:0<K)
variable (F:LiftVector→ℝ)(hF:∀z,0≤F z)
variable (hFourier:∀z α β,‖actualOldHistoryBandFourier432 hs z α β‖≤F z)
variable (BT BE:ℝ)
variable (hTS:Summable(actualOldHistoryTransportScalarPathPrice432 stride a F))
variable (hTB:(∑'p,actualOldHistoryTransportScalarPathPrice432 stride a F p)≤BT)
variable (hES:Summable(actualOldHistoryErrorScalarPathPrice432 stride a η K F))
variable (hEB:(∑'p,actualOldHistoryErrorScalarPathPrice432 stride a η K F p)≤BE)
local notation "tb"=>3*ENNReal.ofReal BT
local notation "eb"=>3*ENNReal.ofReal BE
local notation "Sb"=>tb*(1-eb)⁻¹
variable (hPin:∀(h:ActualStationaryHChannel) α β,‖actualStationaryHPin h α β‖≤1)
variable (hReal:∀α β,‖Paper.realForm α β‖≤1)

/-- Literal unaveraged complete sign positive row on any
field and seam. Actual Fourier profile and compact cap
price is independent of the raw field. -/
theorem actualOldHistoryUnsymPhysicalSignRow432(W:Paper.GaugeField N)(k:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(i:SpinSite N)(c:Fin 3):
    (actualOldHistoryUnsymSignBank432 hs W k η K readMap stride a).positiveRowMass i c≤Sb:=by
  let T:=actualOldHistoryBandTransportBank432 hs W k readMap stride a
  let E:=actualOldHistoryBandErrorBank432 hs W k η K readMap stride a
  have hT:∀i c,T.positiveRowMass i c≤tb:=
    actualOldHistoryPhysicalPositiveTransportRow432 hs W k readMap stride a F hFourier BT hTS hTB
  have hE:∀i c,E.positiveRowMass i c≤eb:=
    actualOldHistoryPhysicalPositiveErrorRow432 hs W k readMap stride a η K hη hK F hF hFourier BE hES hEB
  exact (positiveRowMass_mul_le T (series actualBandBinomialCoefficient E.pow) i c
    ((1-eb)⁻¹) (actualOldHistoryBinomialPowerRow432 E eb hE)).trans
    (mul_le_mul_right' (hT i c) _)

theorem actualOldHistoryUnsymPhysicalSignColumn432(W:Paper.GaugeField N)(k:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(j:SpinSite N)(d:Fin 3):
    (actualOldHistoryUnsymSignBank432 hs W k η K readMap stride a).positiveColumnMass j d≤Sb:=by
  let T:=actualOldHistoryBandTransportBank432 hs W k readMap stride a
  let E:=actualOldHistoryBandErrorBank432 hs W k η K readMap stride a
  have hT:∀j d,T.positiveColumnMass j d≤tb:=
    actualOldHistoryPhysicalPositiveTransportColumn432 hs W k readMap stride a F hFourier BT hTS hTB
  have hE:∀j d,E.positiveColumnMass j d≤eb:=
    actualOldHistoryPhysicalPositiveErrorColumn432 hs W k readMap stride a η K hη hK F hF hFourier BE hES hEB
  exact (positiveColumnMass_mul_le T (series actualBandBinomialCoefficient E.pow) j d tb hT).trans
    (mul_le_mul_left' (actualOldHistoryBinomialPowerColumn432 E eb hE j d) _)

local notation "P"=>actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a
theorem actualOldHistorySymmetricProjectionPhysicalRow432(i:SpinSite N)(c:Fin 3):
    P.positiveRowMass i c≤ENNReal.ofReal (1/2:ℝ)*(1+136*Sb):=
  actualOldHistorySymmetricProjectionRowPrice432 hs U cut η K r stride a Sb
    (fun h=>actualOldHistoryUnsymPhysicalSignRow432 hs stride a η K hη hK F hF hFourier BT BE
      hTS hTB hES hEB (actualStationaryHPullField h 0 U)
      (actualOldSignedPhysicalPulledCut432 h 0 cut) (r∘actualStationaryHPositiveRead h 0))
    (fun h=>actualOldHistoryUnsymPhysicalSignColumn432 hs stride a η K hη hK F hF hFourier BT BE
      hTS hTB hES hEB (actualStationaryHPullField h 0 U)
      (actualOldSignedPhysicalPulledCut432 h 0 cut) (r∘actualStationaryHPositiveRead h 0))
    hPin hReal i c

theorem actualOldHistorySymmetricProjectionPhysicalColumn432(j:SpinSite N)(d:Fin 3):
    P.positiveColumnMass j d≤ENNReal.ofReal (1/2:ℝ)*(1+136*Sb):=
  actualOldHistorySymmetricProjectionColumnPrice432 hs U cut η K r stride a Sb
    (fun h=>actualOldHistoryUnsymPhysicalSignRow432 hs stride a η K hη hK F hF hFourier BT BE
      hTS hTB hES hEB (actualStationaryHPullField h 0 U)
      (actualOldSignedPhysicalPulledCut432 h 0 cut) (r∘actualStationaryHPositiveRead h 0))
    (fun h=>actualOldHistoryUnsymPhysicalSignColumn432 hs stride a η K hη hK F hF hFourier BT BE
      hTS hTB hES hEB (actualStationaryHPullField h 0 U)
      (actualOldSignedPhysicalPulledCut432 h 0 cut) (r∘actualStationaryHPositiveRead h 0))
    hPin hReal j d

end Step17Source.Occupied.Marked
