import ActualOldOrdinaryOriginalCorrectedKTCore432
import ActualOldOrdinaryCountablePositiveLinear432
/-! Actual retained B=1+(1-P)Gin P path branch. Its positive mass
and nonidentity branch price use the same prior stationary Gin; no
claim that an arbitrary supplied Gin meets the original weak bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable
variable {N:ℕ}[NeZero N]{Read:Type}
theorem actualOldOrdinaryOriginalStationaryMass432
    (Gin P:ActualOldOrdinaryOriginalFineBank432 N Read)(g p:ℝ≥0∞)
    (hGr:∀x c,Gin.positiveRowMass x c≤g)(hGc:∀x c,Gin.positiveColumnMass x c≤g)
    (hPr:∀x c,P.positiveRowMass x c≤p)(hPc:∀x c,P.positiveColumnMass x c≤p)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let C:=actualOldOrdinaryOriginalColorStationaryC432 Gin P
    let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
    C.positiveRowMass x c≤(1+p)*g*p ∧ C.positiveColumnMass x c≤(1+p)*g*p ∧
    B.positiveRowMass x c≤1+(1+p)*g*p ∧ B.positiveColumnMass x c≤1+(1+p)*g*p:=by
  let P0:=ActualCountableColorPath.one.add (P.scale (-1))
  let C:=actualOldOrdinaryOriginalColorStationaryC432 Gin P
  let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
  have hP0r(x c):P0.positiveRowMass x c≤1+p:=by
    unfold P0
    rw [ActualCountableColorPath.positiveRowMass_add,ActualCountableColorPath.positiveRowMass_one,ActualCountableColorPath.positiveRowMass_scale]
    simp only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul]
    exact add_le_add_right (hPr x c) _
  have hP0c(x c):P0.positiveColumnMass x c≤1+p:=by
    unfold P0
    rw [ActualCountableColorPath.positiveColumnMass_add,ActualCountableColorPath.positiveColumnMass_one,ActualCountableColorPath.positiveColumnMass_scale]
    simp only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul]
    exact add_le_add_right (hPc x c) _
  have hCr:C.positiveRowMass x c≤(1+p)*g*p:=by
    unfold C actualOldOrdinaryOriginalColorStationaryC432
    exact (ActualCountableColorPath.positiveRowMass_mul_le (P0.mul Gin) P x c p hPr).trans
      (mul_le_mul_right' ((ActualCountableColorPath.positiveRowMass_mul_le P0 Gin x c g hGr).trans (mul_le_mul_right' (hP0r x c) _)) _)
  have hCc:C.positiveColumnMass x c≤(1+p)*g*p:=by
    unfold C actualOldOrdinaryOriginalColorStationaryC432
    have hPG(x c):(P0.mul Gin).positiveColumnMass x c≤(1+p)*g:=
      (ActualCountableColorPath.positiveColumnMass_mul_le P0 Gin x c (1+p) hP0c).trans (mul_le_mul_left' (hGc x c) _)
    exact (ActualCountableColorPath.positiveColumnMass_mul_le (P0.mul Gin) P x c ((1+p)*g) hPG).trans
      (mul_le_mul_left' (hPc x c) _)
  refine ⟨hCr,hCc,?_,?_⟩
  · unfold actualOldOrdinaryOriginalColorStationaryB432
    rw [ActualCountableColorPath.positiveRowMass_add,ActualCountableColorPath.positiveRowMass_one]
    exact add_le_add_right hCr _
  · unfold actualOldOrdinaryOriginalColorStationaryB432
    rw [ActualCountableColorPath.positiveColumnMass_add,ActualCountableColorPath.positiveColumnMass_one]
    exact add_le_add_right hCc _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryMass432
