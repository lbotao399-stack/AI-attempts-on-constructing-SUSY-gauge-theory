import ActualOldNativeFirstW1QuantitativeContourFourier432
import ActualOldOrdinaryActualEndOrderRead432
import ActualOldOrdinaryEndPhysicalPointwiseBase432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
theorem actualOldNativeFirstW1FreeEndPointwise432:
  ∃η K:ℝ,0<η ∧ 0≤K ∧
  ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀(j:Fin 4)(r:ActualOldNativeCellSpin432 L)(d:LiftVector),
    ‖actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 1 L (by decide) hL) d j r‖≤
      K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/((L:ℝ)*Real.sqrt L) ∧
    ‖actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 1 L (by decide) hL) d r j‖≤
      K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/((L:ℝ)*Real.sqrt L):=by
  obtain ⟨w,D,hw,hwπ,hD,h⟩:=actualOldOrdinaryActualEndAliasPhysicalUniform432 5
  let η:=w/2
  let K:=Real.exp (4*w)*D*(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  have hη:0<η:=by positivity
  have hηw:η<w:=by dsimp [η];linarith
  refine ⟨η,K,hη,by dsimp [K];positivity,?_⟩
  intro L hL hodd h3 j r d
  let s:=actualOldNativeFirstSmoothHistory432 L hL
  have hAd:ActualOldOrdinarySpinAdmitted432 [s]:=by
    simp [ActualOldOrdinarySpinAdmitted432,s,actualOldNativeFirstSmoothHistory432,hodd,h3]
  have ho:∀a∈[s],a.L%2=1:=by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact hodd
  have hp(particle:Bool):
    ‖actualOldOrdinaryActualEndCoefficient432 s [] j particle d r‖≤
      K*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/((L:ℝ)*Real.sqrt L):=by
    let F:=actualOldOrdinaryActualEndAlias432 s [] j particle
    have hh:=h s [] rfl hAd (by simp [s,actualOldNativeFirstSmoothHistory432]) ho j particle
    rw [actualOldOrdinaryActualEndCoefficientRealizes432 s [] ho]
    have hP:=actualOldOrdinaryEndPhysicalPointwise432 L 4 hL hodd (by decide) F η w D hη hηw hD hh.1 r
      (hh.2.1 r) (hh.2.2 r) (actualOldOrdinaryActualEndDisplacement432 particle d)
    rw [actualOldOrdinaryActualEndDisplacementLength432] at hP
    exact hP
  constructor
  · rw [actualOldNativeFirstW1ParticleFourierRebind432]
    exact hp true
  · rw [actualOldNativeFirstW1HoleFourierRebind432]
    exact hp false
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1FreeEndPointwise432
