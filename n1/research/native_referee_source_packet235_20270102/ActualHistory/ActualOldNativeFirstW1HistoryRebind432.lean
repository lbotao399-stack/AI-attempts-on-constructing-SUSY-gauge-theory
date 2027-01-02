import ActualOldNativeFreeCellCompression432
import ActualOldNativeFirstAlignedSharpFreeCore432
import ActualOldOrdinaryHistoryPhysicalEndLiteral432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.OriginalOccupiedBandBilinearPole851 Matrix Complex
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1800000
theorem actualOldNativeSmoothBandHistoryRebind432
    (steps:List ActualOrdinaryHistoryStep)(M:ℕ)(hM:0<M)
    (hW:actualOldOrdinarySpinWidthLiteral432 steps=M)
    (hF:∀q,actualOldOrdinarySpinFilterLiteral432 steps q=histBox M q^4)
    (p:HistMomentum):
    actualOldNativeRegularBandProjection432 M hM .smooth p=
      actualOldOrdinaryVariableSpinProjectionLiteral432 steps p:=by
  subst M
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hMc:(M:ℂ)≠0:=by exact_mod_cast hM.ne'
  have hD:actualOldNativeBandD432 M p=actualOldOrdinarySpinPrincipalDLiteral432 steps p:=by
    unfold actualOldNativeBandD432 actualOldOrdinarySpinPrincipalDLiteral432
    rfl
  have hW':actualOldNativeBandW432 M p=actualOldOrdinarySpinPrincipalWLiteral432 steps p:=by
    unfold actualOldNativeBandW432 actualOldOrdinarySpinPrincipalWLiteral432
    rfl
  have hd:actualOldNativeBandd432 M p=actualOldOrdinarySpinPrincipaldLiteral432 steps p:=by
    rfl
  have hA:actualOldNativeBandA432 M .smooth p=actualOldOrdinarySpinPrincipalALiteral432 steps p:=by
    unfold actualOldNativeBandA432 actualOldOrdinarySpinPrincipalALiteral432
    rw [hF]
    simp [actualOldNativeBandTheta432,actualOldNativeBandBoxPower432,hMc,← pow_mul]
    rfl
  have hU:actualOldNativeBandNonprincipal432 M hM .smooth p=actualOldOrdinarySpinNonprincipalLiteral432 steps p:=by
    funext i
    unfold actualOldNativeBandNonprincipal432 actualOldOrdinarySpinNonprincipalLiteral432
    apply Finset.sum_congr rfl
    intro r _
    unfold actualOldNativeBandAliasVector432
    simp only [hF,actualOldNativeBandTheta432,actualOldNativeBandBoxPower432]
    rw [←pow_mul]
    change (1/(M:ℂ))* (histBox M (histAliasMomentum M p r)^8)*
      Complex.sin (histAliasMomentum M p r i)/
      (actualOldOrdinaryBandOmegaLiteral432 (histAliasMomentum M p r)+actualOldOrdinaryBandKLiteral432 (histAliasMomentum M p r))=_
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    dsimp [M]
    norm_num <;> ring
  have hH:actualOldNativeBandH432 M hM .smooth p=actualOldOrdinaryVariableSpinHden432 steps p:=by
    unfold actualOldNativeBandH432 actualOldOrdinaryVariableSpinHden432
    rw [hD,hA,hW',hU,hd]
  have hN:actualOldNativeBandNum432 M hM .smooth p=actualOldOrdinaryVariableSpinNum432 steps p:=by
    unfold actualOldNativeBandNum432 actualOldOrdinaryVariableSpinNum432
    rw [hD,hA,hU,hd]
  unfold actualOldNativeRegularBandProjection432 actualOldNativeRegularBandSymbol432
    actualOldOrdinaryVariableSpinProjectionLiteral432 actualOldOrdinaryPaperBandProjection432
    actualOldOrdinaryPaperGBlock432
  rw [hH,hD,hN]
  rfl
theorem actualOldNativeHistBoxOne432(p:HistMomentum):histBox 1 p=1:=by
  unfold histBox
  simp
theorem actualOldNativeFirstFineBandHistoryRebind432(p:HistMomentum):
    actualOldNativeRegularBandProjection432 1 (by decide) .smooth p=
      actualOldOrdinaryVariableSpinProjectionLiteral432 [] p:=
  actualOldNativeSmoothBandHistoryRebind432 [] 1 (by decide) rfl
    (fun q=>by simp [actualOldNativeHistBoxOne432,actualOldOrdinarySpinFilterLiteral432]) p

def actualOldNativeFirstSmoothHistory432(L:ℕ)(hL:0<L):ActualOrdinaryHistoryStep:=⟨L,hL,5,1⟩
theorem actualOldNativeFirstCoarseBandHistoryRebind432(L:ℕ)(hL:0<L)(p:HistMomentum):
    actualOldNativeRegularBandProjection432 L hL .smooth p=
      actualOldOrdinaryVariableSpinProjectionLiteral432 [actualOldNativeFirstSmoothHistory432 L hL] p:=
  actualOldNativeSmoothBandHistoryRebind432 [actualOldNativeFirstSmoothHistory432 L hL] L hL
    (by simp [actualOldOrdinarySpinWidthLiteral432,actualOldNativeFirstSmoothHistory432])
    (fun q=>by simp [actualOldOrdinarySpinFilterLiteral432,actualOldOrdinarySpinWidthLiteral432,actualOldNativeFirstSmoothHistory432]) p
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstFineBandHistoryRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstCoarseBandHistoryRebind432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeFirstOffsetRebind432 (L:ℕ)(d:ActualOldNativeSmoothOffsetChoice432 L):
 actualOldNativeSmoothTotalOffset432 L d = actualFirstVariableOffset L 4 d := by
 funext i
 unfold actualOldNativeSmoothTotalOffset432 actualFirstVariableOffset
 simp [Finset.sum_sub_distrib]
theorem actualOldNativeFirstColumnRebind432 (L:ℕ)(p:HistMomentum)(a:ActualOldNativeCellSpin432 L)(b:Fin 4):
 actualOldNativeCellSmoothColumn432 L p a b=
 if a.2=b then actualOldOrdinaryVariableColumnLiteral432 L 4 p a.1 else 0:=by
 unfold actualOldNativeCellSmoothColumn432 actualOldOrdinaryVariableColumnLiteral432
 simp_rw [actualOldNativeFirstOffsetRebind432]
 rfl
theorem actualOldNativeFirstAFHistoryRebind432 (L:ℕ)(p:HistMomentum):
 actualOldNativeCellAF432 L p = actualOldOrdinaryVariableAFLiteral432 L 4 p:=by
 ext a b
 cases a with
 | inl a => rfl
 | inr a =>
   simp [actualOldNativeCellAF432,actualOldOrdinaryVariableAFLiteral432,
     actualOldNativeFirstColumnRebind432,eq_comm]
theorem actualOldNativeFirstAGHistoryRebind432 (L:ℕ)(p:HistMomentum):
 actualOldNativeCellAG432 L p = actualOldOrdinaryVariableAGLiteral432 L 4 p:=by
 ext a b
 cases a with
 | inl a =>
   simp [actualOldNativeCellAG432,actualOldOrdinaryVariableAGLiteral432, actualOldNativeFirstColumnRebind432]
 | inr a => rfl
theorem actualOldNativeFirstFineMatrixHistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellFineBand432 1 L (by decide) .smooth p=
 actualOldOrdinaryHistoryFineBandLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p:=by
 unfold actualOldNativeCellFineBand432 actualOldOrdinaryHistoryFineBandLiteral432 actualOldOrdinaryCellFineBandLiteral432
 dsimp only [actualOldNativeFirstSmoothHistory432]
 simp_rw [actualOldNativeFirstFineBandHistoryRebind432]
 rfl
theorem actualOldNativeFirstW1GramHistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellCompressionGram432 1 L (by decide) hL p=
 actualOldOrdinaryHistoryCellGramLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p:=by
 unfold actualOldNativeCellCompressionGram432 actualOldOrdinaryHistoryCellGramLiteral432
 simp only [Nat.mul_one,actualOldNativeFirstAFHistoryRebind432,actualOldNativeFirstAGHistoryRebind432,
   actualOldNativeFirstFineMatrixHistoryRebind432 L hL,
   actualOldNativeFirstCoarseBandHistoryRebind432]
 rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1GramHistoryRebind432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeFirstW1ResolventHistoryRebind432 (L:ℕ)(hL:0<L)(ζ:ℂ)(p:HistMomentum):
 actualOldNativeCellCompressionResolvent432 1 L (by decide) hL ζ p=
 (actualOldOrdinaryHistoryCellGramLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p-ζ•1)⁻¹:=by
 unfold actualOldNativeCellCompressionResolvent432
 rw [actualOldNativeFirstW1GramHistoryRebind432]
 rfl
theorem actualOldNativeFirstW1CoarseMatrixHistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellCoarseBand432 1 L (by decide) hL p=
 actualOldOrdinaryVariableSpinProjectionLiteral432 [actualOldNativeFirstSmoothHistory432 L hL] p:=by
 unfold actualOldNativeCellCoarseBand432
 simp only [Nat.mul_one,actualOldNativeFirstCoarseBandHistoryRebind432]
theorem actualOldNativeFirstW1KHistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellKrow432 1 L (by decide) hL p=
 actualOldOrdinaryHistoryCellKLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p:=by
 unfold actualOldNativeCellKrow432 actualOldOrdinaryHistoryCellKLiteral432
 rw [actualOldNativeFirstFineMatrixHistoryRebind432 L hL,
   actualOldNativeFirstAFHistoryRebind432,actualOldNativeFirstW1ResolventHistoryRebind432]
 simp only [zero_smul,sub_zero]
 rfl
theorem actualOldNativeFirstW1THistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellTrow432 1 L (by decide) hL p=
 actualOldOrdinaryHistoryCellTLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p:=by
 unfold actualOldNativeCellTrow432 actualOldOrdinaryHistoryCellTLiteral432
 rw [actualOldNativeFirstW1CoarseMatrixHistoryRebind432,
   actualOldNativeFirstAGHistoryRebind432,actualOldNativeFirstW1ResolventHistoryRebind432]
 simp only [zero_smul,sub_zero]
 rfl
theorem actualOldNativeFirstW1ParticleHistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellParticleEndSymbol432 1 L (by decide) hL p=
 actualOldOrdinaryHistoryCellEpLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p:=by
 unfold actualOldNativeCellParticleEndSymbol432 actualOldOrdinaryHistoryCellEpLiteral432
 rw [actualOldNativeFirstW1THistoryRebind432,actualOldNativeFirstAFHistoryRebind432]
 rfl
theorem actualOldNativeFirstW1HoleHistoryRebind432 (L:ℕ)(hL:0<L)(p:HistMomentum):
 actualOldNativeCellHoleEndSymbol432 1 L (by decide) hL p=
 actualOldOrdinaryHistoryCellEhLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] p:=by
 unfold actualOldNativeCellHoleEndSymbol432 actualOldOrdinaryHistoryCellEhLiteral432
 rw [actualOldNativeFirstW1KHistoryRebind432,actualOldNativeFirstAGHistoryRebind432,
  actualOldNativeFirstW1CoarseMatrixHistoryRebind432]
 rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1ResolventHistoryRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1ParticleHistoryRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1HoleHistoryRebind432
