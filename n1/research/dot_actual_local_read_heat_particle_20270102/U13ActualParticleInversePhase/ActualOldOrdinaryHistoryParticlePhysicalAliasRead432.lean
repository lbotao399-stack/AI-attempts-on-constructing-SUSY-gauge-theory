import ActualOldOrdinaryHistoryEndsAlias432
/-! Exact actual physical particle row is inverse cell alias DFT
from the same original Ep_phys U=Ep_alias and UUi=1. Generic
actual momenta with genuine alias Gram unit. No pointwise star
or independent coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryHistoryParticlePhysicalAliasRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:s.L%2=1)(p:HistMomentum)
    (hG:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail p).det)
    (r:HistAlias s.L)(j:Fin 4)(k:Fin 4):
    actualOldOrdinaryHistoryCellEpLiteral432 s tail p j (r,k)=
      (∑l:HistAlias s.L,(actualAliasPhysicalPhase432 s.L p l r)⁻¹*
        actualOldOrdinaryHistoryEpAlias432 s tail p j (l,k))/(s.L:ℂ)^2:=by
  let L:=s.L
  let E:=actualOldOrdinaryHistoryCellEpLiteral432 s tail p
  let Ea:=actualOldOrdinaryHistoryEpAlias432 s tail p
  let U:=actualOldOrdinarySpinCellDFT432 L p
  let Ui:=actualOldOrdinarySpinCellIDFT432 L p
  have he:E*U=Ea:=(actualOldOrdinaryHistoryEndsAlias432 s tail hodd p hG).1
  have hUU:U*Ui=1:=(actualOldOrdinarySpinCellDFTInverse432 L s.hL p).2
  have hE:E=Ea*Ui:=by rw [←he,Matrix.mul_assoc,hUU,Matrix.mul_one]
  change E j (r,k)=
      (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*Ea j (l,k))/(L:ℂ)^2
  rw [hE,Matrix.mul_apply,Fintype.sum_prod_type]
  have hh(l:HistAlias L):(∑b:Fin 4,Ea j (l,b)*Ui (l,b) (r,k))=
      (actualAliasPhysicalPhase432 L p l r)⁻¹*Ea j (l,k)/(L:ℂ)^2:=by
    rw [Finset.sum_eq_single k]
    · simp [Ui,actualOldOrdinarySpinCellIDFT432,actualOldOrdinaryCellIDFT432];ring
    · intro b _ hb;simp [Ui,actualOldOrdinarySpinCellIDFT432,hb]
    · simp
  simp_rw [hh]
  rw [Finset.sum_div]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryParticlePhysicalAliasRead432
