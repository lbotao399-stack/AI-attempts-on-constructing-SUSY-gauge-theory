import ActualOldOrdinaryActualEndOrderRead432
/-! Actual reconstructed original ordinary Ep/Eh smooth inherited
end L² price for both 0/1 orders, uniform before all odd admitted
L and deeper periods. Original particle reflected displacement
removed only in the even cover norm, not from the coefficient.
Startup j=1 explicitly not covered. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryActualEndL2Uniform432(J:ℕ)(hJ4:4≤J-1):
    ∃η:ℝ,0<η ∧ ∃K:Bool→ℝ,(∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(particle b:Bool)(μ:Fin 4)(d:LiftVector),
      Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,
        ‖actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r‖^2)≤
        K b*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*Real.sqrt s.L/
          (s.L:ℝ)^actualOldOrdinaryEndOrder432 b:=by
  obtain ⟨w,D,hw,hwpi,hD,hP⟩:=actualOldOrdinaryActualEndAliasPhysicalUniform432 J
  let η:=w/2
  let K:=actualOldOrdinaryEndOrderConstant432 D w
  have hη:0<η:=by dsimp [η];positivity
  have hηw:η<w:=by dsimp [η];linarith
  have hK:∀b,0≤K b:=actualOldOrdinaryEndOrderConstantNonneg432 D w hD hw.le
  refine ⟨η,hη,K,hK,?_⟩
  intro s tail hJ hA hodd j particle b μ d
  have hm:1≤s.J-1:=by omega
  have h4:4≤s.J-1:=by omega
  have hL:=hodd s (List.mem_cons_self ..)
  let F:=actualOldOrdinaryActualEndAlias432 s tail j particle
  have hF:=hP s tail hJ hA hm hodd j particle
  have hh:=actualOldOrdinarySmoothEndL2ByOrder432 s.L (s.J-1) s.hL hL h4 F η w D hη hηw hwpi hD
    hF.1 hF.2.1 hF.2.2 b μ (actualOldOrdinaryActualEndDisplacement432 particle d)
  have he(r:ActualOldOrdinaryFineCell432 s.L):actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r=
      actualOldOrdinaryEndOrderRead432 s.L s.hL F b μ (actualOldOrdinaryActualEndDisplacement432 particle d) r:=
    actualOldOrdinaryActualEndOrderReadRealizes432 s tail hodd j particle b μ d r
  simp_rw [he]
  rw [actualOldOrdinaryActualEndDisplacementLength432 particle d] at hh
  exact hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndL2Uniform432
