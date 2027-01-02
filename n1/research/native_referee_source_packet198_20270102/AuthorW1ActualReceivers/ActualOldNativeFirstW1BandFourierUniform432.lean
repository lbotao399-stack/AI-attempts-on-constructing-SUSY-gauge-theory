import ActualOldNativeFirstW1HistoryRebind432
import ActualOldOrdinaryHistorySignFourier432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
theorem actualOldNativeRegularBandSignExact432 (M:ℕ)(hM:0<M)(kind:ActualOldNativeColumnKind432)(p:HistMomentum):
 actualOldNativeRegularBandSymbol432 M hM kind p=
 (2:ℂ)•actualOldNativeRegularBandProjection432 M hM kind p-1:=by
 unfold actualOldNativeRegularBandProjection432
 rw [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
 abel
theorem actualOldNativeFirstW1IncomingSignFourierRebind432 (d:LiftVector)(i j:Fin 4):
 actualOldNativeOccupiedSpinFourier432 1 (by decide) .smooth d i j=
 actualOldOrdinaryHistorySignFourier432 [] d i j:=by
 unfold actualOldNativeOccupiedSpinFourier432 actualOldOrdinaryHistorySignFourier432 actualPhysicalScalarComplexCoeff432
 simp_rw [actualOldNativeRegularBandSignExact432,actualOldNativeFirstFineBandHistoryRebind432]
 rfl
theorem actualOldNativeFirstW1OutgoingSignFourierRebind432 (L:ℕ)(hL:0<L)(d:LiftVector)(i j:Fin 4):
 actualOldNativeOccupiedSpinFourier432 L hL .smooth d i j=
 actualOldOrdinaryHistorySignFourier432 [actualOldNativeFirstSmoothHistory432 L hL] d i j:=by
 unfold actualOldNativeOccupiedSpinFourier432 actualOldOrdinaryHistorySignFourier432 actualPhysicalScalarComplexCoeff432
 simp_rw [actualOldNativeRegularBandSignExact432,actualOldNativeFirstCoarseBandHistoryRebind432]
 rfl
theorem actualOldNativeFirstW1BandFourierUniform432:
 ∃η K:ℝ,0<η ∧ 0<K ∧
   ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀d:LiftVector,∀i j:Fin 4,
      ‖actualOldNativeOccupiedSpinFourier432 1 (by decide) .smooth d i j‖≤K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)) ∧
      ‖actualOldNativeOccupiedSpinFourier432 L hL .smooth d i j‖≤K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
 obtain ⟨η,K,hη,hK,h⟩:=actualOldOrdinaryHistorySignFourierUniform432 5
 refine ⟨η,K,hη,hK,?_⟩
 intro L hL hodd h3 d i j
 let s:=actualOldNativeFirstSmoothHistory432 L hL
 have hAd:ActualOldOrdinarySpinAdmitted432 [s]:=by
   simp [ActualOldOrdinarySpinAdmitted432,s,actualOldNativeFirstSmoothHistory432,hodd,h3]
 have ho:∀a∈[s],a.L%2=1:=by
   intro a ha
   simp only [List.mem_singleton] at ha
   subst a
   exact hodd
 rw [actualOldNativeFirstW1IncomingSignFourierRebind432,actualOldNativeFirstW1OutgoingSignFourierRebind432]
 exact h s [] rfl hAd (by simp [s,actualOldNativeFirstSmoothHistory432]) ho d i j
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1BandFourierUniform432
