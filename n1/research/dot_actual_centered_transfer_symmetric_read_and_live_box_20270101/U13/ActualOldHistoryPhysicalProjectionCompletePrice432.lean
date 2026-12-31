import ActualOldHistoryPrimitivePositiveFullColor432

/-! Actual literal old cumulative cap projection producer:
physical primitive transport/error row and column, same
complete binomial degree paths and identity branch. The
remaining analytic inputs are the actual fixed-history
Fourier strip and explicit geometric scalar budget. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 ActualCountableColorPath
open scoped BigOperators ENNReal Matrix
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
local notation "tB" => (3*ENNReal.ofReal BT)
local notation "eB" => (3*ENNReal.ofReal BE)

theorem actualOldHistoryPhysicalPositiveTransportRow432(i:SpinSite N)(c:Fin 3):
    T.positiveRowMass i c≤tB:=
  positiveRowMass_constantPath_le T (fun _ _=>rfl) i c BT
    (fun d=>(actualOldHistoryTransportPhysicalCompleteRowPrice432 hs U cut r stride a F hFourier BT
      hTS hTB i c d).1)
    (fun d=>(actualOldHistoryTransportPhysicalCompleteRowPrice432 hs U cut r stride a F hFourier BT
      hTS hTB i c d).2)

theorem actualOldHistoryPhysicalPositiveTransportColumn432(j:SpinSite N)(d:Fin 3):
    T.positiveColumnMass j d≤tB:=
  positiveColumnMass_constantPath_le T (fun _ _=>rfl) j d BT
    (fun c=>(actualOldHistoryTransportPhysicalCompleteColumnPrice432 hs U cut r stride a F hFourier BT
      hTS hTB j c d).1)
    (fun c=>(actualOldHistoryTransportPhysicalCompleteColumnPrice432 hs U cut r stride a F hFourier BT
      hTS hTB j c d).2)

theorem actualOldHistoryPhysicalPositiveErrorRow432(i:SpinSite N)(c:Fin 3):
    E.positiveRowMass i c≤eB:=
  positiveRowMass_constantPath_le E (fun _ _=>rfl) i c BE
    (fun d=>(actualOldHistoryErrorPhysicalCompleteRowPrice432 hs U cut r stride a η K hη hK F hF hFourier
      BE hES hEB i c d).1)
    (fun d=>(actualOldHistoryErrorPhysicalCompleteRowPrice432 hs U cut r stride a η K hη hK F hF hFourier
      BE hES hEB i c d).2)

theorem actualOldHistoryPhysicalPositiveErrorColumn432(j:SpinSite N)(d:Fin 3):
    E.positiveColumnMass j d≤eB:=
  positiveColumnMass_constantPath_le E (fun _ _=>rfl) j d BE
    (fun c=>(actualOldHistoryErrorPhysicalCompleteColumnPrice432 hs U cut r stride a η K hη hK F hF hFourier
      BE hES hEB j c d).1)
    (fun c=>(actualOldHistoryErrorPhysicalCompleteColumnPrice432 hs U cut r stride a η K hη hK F hF hFourier
      BE hES hEB j c d).2)

local notation "P"=>actualOldHistoryBandProjectionBank432 hs U cut η K r stride a

/-- Literal original complete positive path mass; not a norm
of the signed projection. With eB≤1/4 this is finite and
has original bound (1+4tB/3)/2. -/
theorem actualOldHistoryPhysicalPositiveProjectionRow432(i:SpinSite N)(c:Fin 3):
    P.positiveRowMass i c≤ENNReal.ofReal ‖(1/2:ℂ)‖*(1+tB*(1-eB)⁻¹):=by
  unfold actualOldHistoryBandProjectionBank432
  rw [positiveRowMass_scale,positiveRowMass_add,positiveRowMass_one]
  gcongr
  exact (positiveRowMass_mul_le T (series actualBandBinomialCoefficient E.pow) i c ((1-eB)⁻¹)
    (fun j d=>actualOldHistoryBinomialPowerRow432 E eB
      (actualOldHistoryPhysicalPositiveErrorRow432 hs U cut r stride a η K hη hK F hF hFourier BE hES hEB) j d)).trans
    (mul_le_mul_right' (actualOldHistoryPhysicalPositiveTransportRow432 hs U cut r stride a F hFourier BT hTS hTB i c) _)

theorem actualOldHistoryPhysicalPositiveProjectionColumn432(j:SpinSite N)(d:Fin 3):
    P.positiveColumnMass j d≤ENNReal.ofReal ‖(1/2:ℂ)‖*(1+tB*(1-eB)⁻¹):=by
  unfold actualOldHistoryBandProjectionBank432
  rw [positiveColumnMass_scale,positiveColumnMass_add,positiveColumnMass_one]
  gcongr
  exact (positiveColumnMass_mul_le T (series actualBandBinomialCoefficient E.pow) j d tB
    (actualOldHistoryPhysicalPositiveTransportColumn432 hs U cut r stride a F hFourier BT hTS hTB)).trans
    (mul_le_mul_left' (actualOldHistoryBinomialPowerColumn432 E eB
      (actualOldHistoryPhysicalPositiveErrorColumn432 hs U cut r stride a η K hη hK F hF hFourier BE hES hEB) j d) _)

end
end Step17Source.Occupied.Marked
