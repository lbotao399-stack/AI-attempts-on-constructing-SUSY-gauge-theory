import ActualOldOrdinaryHistoryRegularHoleAliasCap432
import ActualOldOrdinaryHistoryRegularHoleAliasAnalytic432
import ActualOldOrdinaryHistoryRegularParticleRowAliasCap432
import ActualOldOrdinaryHistoryRegularParticleRowAliasAnalytic432
import ActualOldOrdinaryNonprincipalGraphUniformPrice432
import ActualOldOrdinaryProjectionUniformStrip432
/-! Actual jointly regular hole and particle row aliases, one
analytic width and before-all-L envelope at fixed original J
for every admitted odd history. No bare principal inverse, no
independent hP/hX/hH/t0 callbacks. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000

theorem actualOldOrdinaryRegularEndAliasUniformStrip432(J:ℕ):
    ∃η D:ℝ,0<η ∧ 0≤D ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(l:HistAlias s.L)(k:Fin 4)(p:HistMomentum),p∈actualHistoryComplexBox432 η→
      DifferentiableAt ℂ (fun x=>actualOldOrdinaryHistoryRegularHoleAlias432 s tail j x l k) p ∧
      DifferentiableAt ℂ (fun x=>actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j x l k) p ∧
      ‖actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l k‖≤
        D*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l ∧
      ‖actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l k‖≤
        D*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l:=by
  obtain ⟨ηP,B0,hηP,hB0,hP⟩:=actualOldOrdinaryProjectionUniformStrip432 J
  obtain ⟨ηH,δ,hηH,hδ,hH⟩:=actualOldOrdinaryHdenUniformStripActual432 J
  let κ:=actualOldOrdinaryWilsonConeκ432
  let w:ℝ:=min (Real.pi/2) (min (1/40000) (min (κ*Real.pi/16) (actualHistPrincipalLineLowerConst432/4)))
  let η:=min ηP (min ηH w)
  let B:=B0+1
  let V:=actualOldOrdinaryNonprincipalGraphConstant432 J w
  let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*(J-1))
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let c:=actualOldNativePrincipalBoxLower432 w
  let D:=Q*B+8*Q*V*B+(B+Q^2*(8*V*B)*S)/c^(J-1)
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hpc:0<actualHistPrincipalLineLowerConst432:=by unfold actualHistPrincipalLineLowerConst432;positivity
  have hw:0<w:=lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hwπ:w≤Real.pi/2:=min_le_left _ _
  have hw1:w≤1/40000:=(min_le_right _ _).trans (min_le_left _ _)
  have hwκ:w≤κ*Real.pi/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwc:w≤actualHistPrincipalLineLowerConst432/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη:0<η:=lt_min hηP (lt_min hηH hw)
  have hηP':η≤ηP:=min_le_left _ _
  have hηH':η≤ηH:=(min_le_right _ _).trans (min_le_left _ _)
  have hηw:η≤w:=(min_le_right _ _).trans (min_le_right _ _)
  have hB:0≤B:=by dsimp [B];positivity
  have hV:0≤V:=actualOldOrdinaryNonprincipalGraphConstantNonneg432 J w
  have hQ:0≤Q:=by dsimp [Q,actualHistAliasLineConstant432];positivity
  have hS:0≤S:=by dsimp [S];positivity
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 w
  have hD:0≤D:=by dsimp only [D];positivity
  refine ⟨η,D,hη,hD,?_⟩
  intro s tail hJ hAd hm hodd j l k p hp
  have hL:=hodd s (List.mem_cons_self ..)
  have hM:=actualOldOrdinarySpinWidthOddFromSteps432 tail (fun a ha=>hodd a (List.mem_cons_of_mem s ha))
  have hpP:p∈actualHistoryComplexBox432 ηP:=fun i=>
    ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hηP'⟩
  have hpH:p∈actualHistoryComplexBox432 ηH:=fun i=>
    ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hηH'⟩
  have hx(i:Fin 4):|(p i).re|≤3*Real.pi/2:=by
    have hh:|(p i).re|<Real.pi+η:=(hp i).1
    linarith
  have hy(i:Fin 4):|(p i).im|≤w:=(hp i).2.le.trans hηw
  have hH0:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0:=
    norm_pos_iff.mp (lt_of_lt_of_le hδ (hH s tail hJ hAd hm hodd p hpH))
  have ht0:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0:=
    (actualOldOrdinaryVariableAliasTPrincipalSquareInv432 s.L (s.J-1) s.hL p w hw.le
      (by linarith) (by linarith) hx hy).1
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
  refine ⟨actualOldOrdinaryRegularHoleAliasAnalytic432 s tail hL hM p w hw.le (by linarith)
      (by dsimp [κ] at hwκ;linarith) hx hy hH0 ht0 j l k,
    actualOldOrdinaryRegularParticleRowAliasAnalytic432 s tail hL hM p w hw.le (by linarith)
      (by dsimp [κ] at hwκ;linarith) hx hy hH0 ht0 j l k,?_,?_⟩
  · simpa only [D,Q,S,c,hJ] using actualOldOrdinaryRegularHoleAliasCap432 s tail hL hm p w B V hw.le
      (by linarith) (by linarith) hB hV hx hy hPB hX j l k
  · simpa only [D,Q,S,c,hJ] using actualOldOrdinaryRegularParticleRowAliasCap432 s tail hL hm p w B V hw.le
      (by linarith) (by linarith) hB hV hx hy hCB hX j l k
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularEndAliasUniformStrip432
