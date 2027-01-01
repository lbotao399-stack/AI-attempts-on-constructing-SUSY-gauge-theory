import ActualOldHistoryBandScalarStripSums432
import ActualOldHistorySymmetricProjectionPhysicalPrice432

/-! Actual full chosen symmetric projection complete positive
rows and columns from one fixed-history pointwise Fourier
strip, positive cap Kη and true converted physical rate.
Scalar T and E summability/budgets are supplied, not caller
premises. True Pin/realForm entry receipts still named.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountableColorPath
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
variable (η K:ℝ)(hη:0<η)(hK:0<K)
variable (C σ:ℝ)(hC:0≤C)(hε:0<(σ-2*a*stride)/2)
local notation "F"=>actualOldHistoryStripProfile432 C σ
variable (hFourier:∀z α β,‖actualOldHistoryBandFourier432 hs z α β‖≤F z)
variable (hPin:∀(h:ActualStationaryHChannel) α β,‖actualStationaryHPin h α β‖≤1)
variable (hReal:∀α β,‖Paper.realForm α β‖≤1)
local notation "BT"=>4*C*actualOldHistoryLiftExpMass432 (σ-a*stride)
local notation "BE"=>32*C^2*K*η*(actualOldHistoryBandPolySpare432 ((σ-2*a*stride)/2))^2*
  (actualOldHistoryLiftExpMass432 ((σ-2*a*stride)/2))^2
local notation "Sb"=>3*ENNReal.ofReal BT*(1-3*ENNReal.ofReal BE)⁻¹
local notation "P"=>actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a

theorem actualOldHistorySymProjectionStripDirectRow432(i:SpinSite N)(c:Fin 3):
    P.positiveRowMass i c≤ENNReal.ofReal (1/2:ℝ)*(1+136*Sb):=by
  have hδ:0<σ-a*stride:=by nlinarith [mul_nonneg ha (show 0≤(stride:ℝ) by positivity)]
  have hT:=actualOldHistoryTransportScalarStripSum432 C σ a stride hC hδ
  have hE:=actualOldHistoryErrorScalarStripSumBound432 C σ a K η stride hC ha hK.le hη.le hε
  exact actualOldHistorySymmetricProjectionPhysicalRow432 hs U cut r stride a η K hη hK F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hFourier BT BE hT.1 hT.2.le hE.1 hE.2
    hPin hReal i c

theorem actualOldHistorySymProjectionStripDirectColumn432(j:SpinSite N)(d:Fin 3):
    P.positiveColumnMass j d≤ENNReal.ofReal (1/2:ℝ)*(1+136*Sb):=by
  have hδ:0<σ-a*stride:=by nlinarith [mul_nonneg ha (show 0≤(stride:ℝ) by positivity)]
  have hT:=actualOldHistoryTransportScalarStripSum432 C σ a stride hC hδ
  have hE:=actualOldHistoryErrorScalarStripSumBound432 C σ a K η stride hC ha hK.le hη.le hε
  exact actualOldHistorySymmetricProjectionPhysicalColumn432 hs U cut r stride a η K hη hK F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hFourier BT BE hT.1 hT.2.le hE.1 hE.2
    hPin hReal j d

end Step17Source.Occupied.Marked
