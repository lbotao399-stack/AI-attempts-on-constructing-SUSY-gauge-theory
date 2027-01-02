import ActualOldNativeFirstW1HistoryRebind432
import ActualOldOrdinaryGramPhysicalZeroFourier432
import ActualOldOrdinaryGramPhysicalContour432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
theorem actualOldNativeFirstW1CorrectorFourierRebind432 (L:ℕ)(hL:0<L)(ζ:ℂ)(d:LiftVector)(i j:ActualOldNativeCellCompression432 L):
 actualOldNativeCellResolventFourier432 1 L (by decide) hL ζ d i j=
 actualOldOrdinaryHistoryContourFourier432 (actualOldNativeFirstSmoothHistory432 L hL) [] ζ i j d:=by
 unfold actualOldNativeCellResolventFourier432 actualOldOrdinaryHistoryContourFourier432 actualPhysicalScalarComplexCoeff432
 simp_rw [actualOldNativeFirstW1ResolventHistoryRebind432]
 rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorFourierRebind432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
theorem actualOldNativeFirstW1ParticleFourierRebind432 (L:ℕ)(hL:0<L)(d:LiftVector)(j:Fin 4)(i:ActualOldNativeCellSpin432 L):
 actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 1 L (by decide) hL) d j i =
 actualPhysicalScalarComplexCoeff432 (fun p=>actualOldOrdinaryHistoryCellEpLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] (actualHistoryRealEmbed432 p) j i) d:=by
 unfold actualOldNativeFreeEndFourier432 actualPhysicalScalarComplexCoeff432
 simp_rw [actualOldNativeFirstW1ParticleHistoryRebind432]
 rfl
theorem actualOldNativeFirstW1HoleFourierRebind432 (L:ℕ)(hL:0<L)(d:LiftVector)(j:Fin 4)(i:ActualOldNativeCellSpin432 L):
 actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 1 L (by decide) hL) d i j =
 actualPhysicalScalarComplexCoeff432 (fun p=>actualOldOrdinaryHistoryCellEhLiteral432 (actualOldNativeFirstSmoothHistory432 L hL) [] (actualHistoryRealEmbed432 p) i j) d:=by
 unfold actualOldNativeFreeEndFourier432 actualPhysicalScalarComplexCoeff432
 simp_rw [actualOldNativeFirstW1HoleHistoryRebind432]
 rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1ParticleFourierRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1HoleFourierRebind432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
theorem actualOldNativeFirstW1GramContour432:
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(t:ℝ)(p:HistMomentum),p∈actualHistoryComplexBox432 (η/(L:ℝ)^2)→
       let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 5
       let lo:=((C*(L:ℝ))⁻¹)^2
       let Z:=actualOldNativeCellCompressionGram432 1 L (by decide) hL p-
         actualOldOrdinaryGramContourPoint432 lo M t•1
       IsUnit Z ∧ ‖Z⁻¹‖≤K*(L:ℝ)^2:=by
  obtain ⟨η,M,K,hη,hM,hK,h⟩:=actualOldOrdinaryGramPhysicalContour432 5
  refine ⟨η,M,K,hη,hM,hK,?_⟩
  intro L hL hodd h3 t p hp
  let s:=actualOldNativeFirstSmoothHistory432 L hL
  have hAd:ActualOldOrdinarySpinAdmitted432 [s]:=by
    simp [ActualOldOrdinarySpinAdmitted432,s,actualOldNativeFirstSmoothHistory432,hodd,h3]
  have ho:∀a∈[s],a.L%2=1:=by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact hodd
  have hh:=h s [] rfl hAd (by simp [s,actualOldNativeFirstSmoothHistory432]) ho t p hp
  rw [actualOldNativeFirstW1GramHistoryRebind432]
  exact hh
theorem actualOldNativeFirstW1CorrectorFourierPrice432:
  ∃η K:ℝ,0<η ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(i j:ActualOldNativeCellCompression432 L)(d:LiftVector),
       ‖actualOldNativeCellResolventFourier432 1 L (by decide) hL 0 d i j‖≤
         K*(L:ℝ)^2*Real.exp (-(η/(L:ℝ)^2)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  obtain ⟨η,M,K,hη,hM,hK,h⟩:=actualOldOrdinaryGramPhysicalZeroFourier432 5
  refine ⟨η,K,hη,hK,?_⟩
  intro L hL hodd h3 i j d
  let s:=actualOldNativeFirstSmoothHistory432 L hL
  have hAd:ActualOldOrdinarySpinAdmitted432 [s]:=by
    simp [ActualOldOrdinarySpinAdmitted432,s,actualOldNativeFirstSmoothHistory432,hodd,h3]
  have ho:∀a∈[s],a.L%2=1:=by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact hodd
  rw [actualOldNativeFirstW1CorrectorFourierRebind432]
  exact h s [] rfl hAd (by simp [s,actualOldNativeFirstSmoothHistory432]) ho i j d

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1GramContour432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorFourierPrice432
