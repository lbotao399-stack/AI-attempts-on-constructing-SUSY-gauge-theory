import ActualOldOrdinaryOriginalContourCellGeometry432
import ActualOldOrdinaryOriginalDirectEndBank432
/-! Literal historical whole-color reference corrector path bank
ActualOccupiedCountableCorrectedCompression432 (12304d6b):
actual mixed compression labels, continuous Gram−ζ Fourier,
actual stored AP and native adMatrix, exact lifted endpoint
and readMap, original positive weight. No separately fitted kernel. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
def actualOldOrdinaryOriginalContourCorrectorBank432{Read:Type}(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (ActualOldOrdinaryPhysicalCompression432 N M) (ActualOldOrdinaryPhysicalCompression432 N M) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=actualOldOrdinaryOriginalContourFineSite432 N M s.L i
    let route:=canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j d)
    if actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i j d then
      (actualOldOrdinaryHistoryContourFourier432 s tail ζ
        (actualOldOrdinaryOriginalContourCellIndex432 N M s.L s.hL i)
        (actualOldOrdinaryOriginalContourCellIndex432 N M s.L s.hL j) d*
        actualOldOrdinaryOriginalPathAP432 N cut x route)•
        adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x route)
    else 0
  lift i j d:=actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j d
  reads i j d:=(actualOldOrdinaryOriginalReadList432 N
    (actualOldOrdinaryOriginalContourFineSite432 N M s.L i)
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j d))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j d)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

theorem actualOldOrdinaryOriginalCorrectorOnePathPrice432{Read:Type}(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a)(F:LiftVector→ℝ)
    (hF:∀d,0≤F d)
    (hA:∀i j:ActualOldOrdinaryCompression432 s.L,∀d,‖actualOldOrdinaryHistoryContourFourier432 s tail ζ i j d‖≤F d)
    (i j:ActualOldOrdinaryPhysicalCompression432 N M)(d:LiftVector)(c e:Fin 3):
    let B:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a
    ‖B.coeff i j d c e‖*B.weight i j d ≤ (if actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i j d
      then F d*Real.exp (a*s.L*(actualOrdinaryEllCoverLength432 d+4)) else 0):=by
  dsimp only
  unfold actualOldOrdinaryOriginalContourCorrectorBank432
  dsimp only
  split_ifs with h
  · simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,actualOldOrdinaryOriginalPathAPNorm432,mul_one]
    apply mul_le_mul
    · exact (mul_le_of_le_one_right (norm_nonneg _) (actualOldOrdinaryOriginalTransportEntry432 _ _ _ _ _ _)).trans (hA _ _ _)
    · apply Real.exp_le_exp.mpr
      have hh:((canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j d)).length:ℝ)≤
          (s.L:ℝ)*(actualOrdinaryEllCoverLength432 d+4):=by exact_mod_cast actualOldOrdinaryOriginalContourLiftLength432 N M s.L s.hL i j d
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh ha
    · positivity
    · exact hF d
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorOnePathPrice432
