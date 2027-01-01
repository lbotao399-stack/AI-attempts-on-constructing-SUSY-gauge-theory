import ActualOldPhysicalRealFormSparsePrice432
import ActualOldHistorySymmetricProjectionStripDirectPrice432

/-! Sharp finite reality cost refinement for the actual chosen
postfull sign extension. Previous conservative 136 bound
remains valid. The literal realForm sparse signed partner
removes that extra 17/2 factor; no native Pin receipt
is invented. Actual transformed labels still retained.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountableColorPath
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
local notation "I"=>SpinSite N
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
local notation "T" h=>actualOldHistoryUnsymSignBank432 hs (actualStationaryHPullField h 0 U)
  (actualOldSignedPhysicalPulledCut432 h 0 cut) η K (r∘actualStationaryHPositiveRead h 0) stride a
local notation "H"=>actualOldHistoryHermitianFullSign432 hs U cut η K r stride a
variable (B:ℝ≥0∞)
variable (hTrow:∀h i c,(T h).positiveRowMass i c≤B)
variable (hTcol:∀h j d,(T h).positiveColumnMass j d≤B)
variable (hPin:∀h α β,‖actualStationaryHPin h α β‖≤1)

theorem actualOldHistorySymmetricFullSignSparseRow432(i:I)(c:Fin 3):
    (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a).positiveRowMass i c≤16*B:=
  actualOldPhysicalRealityAverageSparseRow432 H (16*B)
    (actualOldHistoryHermitianFullSignRowPrice432 hs U cut η K r stride a B hTrow hTcol hPin) i c

theorem actualOldHistorySymmetricFullSignSparseColumn432(j:I)(d:Fin 3):
    (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a).positiveColumnMass j d≤16*B:=
  actualOldPhysicalRealityAverageSparseColumn432 H (16*B)
    (actualOldHistoryHermitianFullSignColumnPrice432 hs U cut η K r stride a B hTrow hTcol hPin) j d

theorem actualOldHistorySymmetricProjectionSparseRow432(i:I)(c:Fin 3):
    (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a).positiveRowMass i c≤
      ENNReal.ofReal (1/2:ℝ)*(1+16*B):=by
  unfold actualOldHistorySymmetricProjectionBank432
  rw [positiveRowMass_scale,positiveRowMass_add,positiveRowMass_one]
  norm_num only [Complex.norm_div,Complex.norm_one,Complex.norm_ofNat]
  exact mul_le_mul_left'
    (add_le_add_left (actualOldHistorySymmetricFullSignSparseRow432 hs U cut η K r stride a
      B hTrow hTcol hPin i c) 1) _
theorem actualOldHistorySymmetricProjectionSparseColumn432(j:I)(d:Fin 3):
    (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a).positiveColumnMass j d≤
      ENNReal.ofReal (1/2:ℝ)*(1+16*B):=by
  unfold actualOldHistorySymmetricProjectionBank432
  rw [positiveColumnMass_scale,positiveColumnMass_add,positiveColumnMass_one]
  norm_num only [Complex.norm_div,Complex.norm_one,Complex.norm_ofNat]
  exact mul_le_mul_left'
    (add_le_add_left (actualOldHistorySymmetricFullSignSparseColumn432 hs U cut η K r stride a
      B hTrow hTcol hPin j d) 1) _

end Step17Source.Occupied.Marked
