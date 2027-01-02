import ActualOldOrdinaryRegularEndAliasAxisMoment432
import ActualOldOrdinaryNonprincipalGraphAxisPrice432
import ActualOldOrdinaryProjectionUniformStrip432
/-! A common before-all-L axis moment for both literal regular
end banks, including m=J−1=1. Actual P strip, actual nonprincipal
tail price with selected axis denominator, no fitted bounds. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryRegularEndAxisMomentUniform432(J:ℕ):
    ∃η R:ℝ,0<η ∧ 0≤R ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(l:HistAlias s.L)(k μ:Fin 4)(p:HistMomentum),p∈actualHistoryComplexBox432 η→
      (1+|actualHistAliasRealOffset432 s.L l μ|)*‖actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l k‖≤
        R*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l ∧
      (1+|actualHistAliasRealOffset432 s.L l μ|)*‖actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l k‖≤
        R*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l:=by
  obtain ⟨ηP,B0,hηP,hB0,hP⟩:=actualOldOrdinaryProjectionUniformStrip432 J
  let κ:=actualOldOrdinaryWilsonConeκ432
  let w:ℝ:=min (Real.pi/2) (min (1/40000) (min (κ*Real.pi/16) (actualHistPrincipalLineLowerConst432/4)))
  let η:=min ηP w
  let B:=B0+1
  let V:=actualOldOrdinaryNonprincipalGraphConstant432 J w
  let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*(J-1))
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let c:=actualOldNativePrincipalBoxLower432 w
  let D:=Q*B+8*Q*V*B+(B+Q^2*(8*V*B)*S)/c^(J-1)
  let R:=D+2*Q*B+8*Q*V*B
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hpc:0<actualHistPrincipalLineLowerConst432:=by unfold actualHistPrincipalLineLowerConst432;positivity
  have hw:0<w:=lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hwπ:w≤Real.pi/2:=min_le_left _ _
  have hw1:w≤1/40000:=(min_le_right _ _).trans (min_le_left _ _)
  have hwκ:w≤κ*Real.pi/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwc:w≤actualHistPrincipalLineLowerConst432/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη:0<η:=lt_min hηP hw
  have hηP':η≤ηP:=min_le_left _ _
  have hηw:η≤w:=min_le_right _ _
  have hB:0≤B:=by dsimp [B];positivity
  have hV:0≤V:=actualOldOrdinaryNonprincipalGraphConstantNonneg432 J w
  have hQ:0≤Q:=by dsimp [Q,actualHistAliasLineConstant432];positivity
  have hS:0≤S:=by dsimp [S];positivity
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 w
  have hD:0≤D:=by dsimp only [D];positivity
  have hR:0≤R:=by dsimp only [R];positivity
  refine ⟨η,R,hη,hR,?_⟩
  intro s tail hJ hAd hm hodd j l k μ p hp
  have hL:=hodd s (List.mem_cons_self ..)
  have hpP:p∈actualHistoryComplexBox432 ηP:=fun i=>
    ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hηP'⟩
  have hx(i:Fin 4):|(p i).re|≤3*Real.pi/2:=by
    have hh:|(p i).re|<Real.pi+η:=(hp i).1
    linarith
  have hy(i:Fin 4):|(p i).im|≤w:=(hp i).2.le.trans hηw
  have hP0(i j':Fin 4):‖actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j'‖≤B0:=
    (hP s tail hJ hAd hm hodd i j').2 p hpP
  have hPB(i j':Fin 4):‖actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j'‖≤B:=
    (hP0 i j').trans (by dsimp [B];linarith)
  have hCB(i j':Fin 4):‖((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p) i j'‖≤B:=by
    rw [Matrix.sub_apply]
    have h1:‖(1:Matrix (Fin 4) (Fin 4) ℂ) i j'‖≤1:=by rw [Matrix.one_apply];split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by dsimp [B];linarith [hP0 i j'])
  have hX(l':HistAlias s.L)(hl:l'≠histPrincipalAlias s.L s.hL)(i:Fin 4):
      ‖actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
        (histAliasMomentum s.L p l')‖≤V*(s.L:ℝ):=by
    simpa only [V,hJ] using actualOldOrdinaryNonprincipalGraphUniformPrice432 s tail hAd hm hL p w hw.le
      (by linarith) (by dsimp [κ] at hwκ;linarith) hx hy l' hl i
  have hAxis(l':HistAlias s.L)(hl:l'≠histPrincipalAlias s.L s.hL)(i:Fin 4):
      ‖actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
        (histAliasMomentum s.L p l')‖≤V*(s.L:ℝ)/(1+|actualHistAliasRealOffset432 s.L l' μ|):=by
    by_cases hμ:actualHistAliasRealOffset432 s.L l' μ=0
    · simpa [hμ] using hX l' hl i
    · simpa only [V,hJ] using actualOldOrdinaryNonprincipalGraphAxisPrice432 s tail hAd hm hL p w hw.le
        (by linarith) (by dsimp [κ] at hwκ;linarith) hx hy l' μ i hμ
  simpa only [R,D,Q,S,c,hJ] using actualOldOrdinaryRegularEndAliasAxisMoment432 s tail hL hm p w B V hw.le
    (by linarith) (by linarith) hB hV hx hy hPB hCB hX μ hAxis j l k
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularEndAxisMomentUniform432
