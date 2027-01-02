import ActualOldOrdinaryOriginalGroupedProjectionSplit432
import ActualOldOrdinaryOriginalGroupedBandWeakMass432
/-! Whole original grouped band projection complete row/column:
degree-zero transport supplied by true local weak geometry,
positive degree by the doubled-rate tail. Literal identity
degree contributes zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

theorem actualOldOrdinaryOriginalGroupedProjectionMass432(N M:ℕ)[NeZero M]
    (steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cut:Fin 4→ZMod M)(η K:ℝ)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(stride:ℕ)(a B σ:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*(2*a)*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (site:ActualOldOrdinaryOriginalNativeSpin432 M→Fin 4→ZMod N)(Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(x:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3)
    (D:ℝ≥0∞)
    (hD:let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
      let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
      let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
      G.positiveRowMass x c≤D ∧ G.positiveColumnMass x c≤D):
    let P:=actualOldOrdinaryOriginalBandProjectionBank432 M steps U cut η K readC stride a
    let F:=actualOldOrdinaryOriginalBandProjectionBank432 M steps (fun _=>1) cut η K readC stride a
    let hP:=actualOldOrdinaryOriginalBandProjectionShape432 M steps U (fun _=>1) cut η K readC stride a
    let GP:=actualOldOrdinaryOriginalGroupedEnd432 N P F hP.equiv site Vcolumn readF a
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(D+A0*(2*E0))
    GP.positiveRowMass x c≤C ∧ GP.positiveColumnMass x c≤C:=by
  have hT:=actualOldOrdinaryOriginalBandTailGroupedMass432 N M steps U cut η K readC stride a B σ ha hB hσ hη hK hstride hF hSmall site Vcolumn readF x c
  have hE(i j:ActualOldOrdinaryOriginalNativeSpin432 M)(c e:Fin 3):=actualOldOrdinaryOriginalGroupedProjectionEntrySplit432 N M steps U cut η K readC stride a site Vcolumn readF i j c e
  dsimp only [] at hT hD ⊢
  constructor
  · unfold ActualCountableColorPath.positiveRowMass at *
    simp only [hE,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    rw [mul_add]
    exact add_le_add (mul_le_mul_left' hD.1 _) hT.1
  · unfold ActualCountableColorPath.positiveColumnMass at *
    simp only [hE,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    rw [mul_add]
    exact add_le_add (mul_le_mul_left' hD.2 _) hT.2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProjectionMass432
