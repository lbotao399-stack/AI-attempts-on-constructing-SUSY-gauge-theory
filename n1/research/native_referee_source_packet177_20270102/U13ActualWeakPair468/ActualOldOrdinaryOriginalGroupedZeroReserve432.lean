import ActualOldOrdinaryOriginalPathReserve432
import ActualOldOrdinaryCountablePositiveLinear432
import ActualOldOrdinaryOriginalGroupedEnd432
/-! Flat-zero branches (all positive E powers and prior Gin terms)
need no Stokes subtraction: actual raw grouped extra canonical route
is paid by a true rate reserve and exact occurrence reindex. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
variable {I J Read:Type}

theorem actualOldOrdinaryOriginalGroupedZeroEntryReserve432(N:ℕ)(a:ℝ)
    {A A' F:ActualCountableColorPath I J Read}(h:ActualOldOrdinaryOriginalPathReserve432 a A A')
    (shape:∀i j,A.Path i j≃F.Path i j)(hF:∀i j p,F.coeff i j p=0)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (i:I)(j:J)(c e:Fin 3):
    (actualOldOrdinaryOriginalGroupedEnd432 N A F shape site U readF a).positiveEntryMass i j c e≤A'.positiveEntryMass i j c e:=by
  unfold ActualCountableColorPath.positiveEntryMass
  rw [←(h.equiv i j).tsum_eq]
  apply ENNReal.tsum_le_tsum
  intro p
  change A.Path i j at p
  unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalGroupedEnd432
  dsimp only []
  rw [hF,zero_mul,sub_zero,←h.coeff_eq]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hp:=h.reserve i j p
  unfold actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432 at hp
  rw [canonicalRoute_length]
  exact hp

theorem actualOldOrdinaryOriginalGroupedZeroMassReserve432(N:ℕ)(a:ℝ)
    {A A' F:ActualCountableColorPath I J Read}(h:ActualOldOrdinaryOriginalPathReserve432 a A A')
    (shape:∀i j,A.Path i j≃F.Path i j)(hF:∀i j p,F.coeff i j p=0)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (i:I)(j:J)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F shape site U readF a
    G.positiveRowMass i c≤A'.positiveRowMass i c ∧ G.positiveColumnMass j e≤A'.positiveColumnMass j e:=by
  constructor
  · exact ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun e=>actualOldOrdinaryOriginalGroupedZeroEntryReserve432 N a h shape hF site U readF i j c e))
  · exact ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>actualOldOrdinaryOriginalGroupedZeroEntryReserve432 N a h shape hF site U readF i j c e))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedZeroEntryReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedZeroMassReserve432
