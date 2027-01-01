import ActualOldNativeTBeforeLAliasBound432
import ActualOldNativeAliasThinBox432
import ActualOldRegisterPositiveRowsUnified432
import ActualHistoryUniformAdmissionAppend432

/-! Direct all-admitted-finer-history actual corrected T bound.
The old and adjacent actual bare histories are the original
fold (not hard-two) and share one smaller complex strip. All
remaining metric caps are the proved actual Author bounds. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000

def actualOldNativeTUniformWidth432(J K:ℕ)(κmin:ℝ):ℝ:=
  min (1/100) (min (actualOldHistUniformHWidth432 J κmin) (actualOldHistUniformHWidth432 K κmin))

def actualOldNativeTUniformConstant432(J K:ℕ)(κmin w:ℝ):ℝ:=
  actualOldNativeTBeforeLConstant432 K w
    (max (actualOldHistUniformGhatUpper432 J κmin) (actualOldHistUniformGhatUpper432 K κmin))
    (actualHistUniformPrincipalm432 K/2)
    (max (actualOldHistUniformMetricUpper432 J κmin) (actualOldHistUniformMetricUpper432 K κmin))
    (actualOldHistUniformHScalarUpper432 K κmin) (actualOldHistUniformHRealLower432 J κmin/2)
    (100*Real.exp 10) κmin

theorem actualOldNativeHistorySnoc432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep):
    actualOldDiagonalHistory432 (steps++[step])=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step:=by
  simp [actualOldDiagonalHistory432,List.foldl_append]

theorem actualOldNativeTUniformOldHistory432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L)(a b:HistTwo):
    ‖actualRegularTAlias (actualOldDiagonalHistory432 steps) step p l a b‖≤
      actualOldNativeTUniformConstant432 J step.J κmin w/(step.L:ℝ)^2*
        actualHistAliasWeight432 step.L step.J l:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let G:=max (actualOldHistUniformGhatUpper432 J κmin) (actualOldHistUniformGhatUpper432 K κmin)
  let g:=actualHistUniformPrincipalm432 K/2
  let H:=max (actualOldHistUniformMetricUpper432 J κmin) (actualOldHistUniformMetricUpper432 K κmin)
  let Hs:=actualOldHistUniformHScalarUpper432 K κmin
  let v:=actualOldHistUniformHRealLower432 J κmin/2
  let Sp:=100*Real.exp 10
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  obtain ⟨hiW,hiWP,hiS⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hoW,hoWP,hoS⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  obtain ⟨hiP,hiPsmall,hiGlo⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hoP,hoPsmall,hoGlo⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  have hw0:w≤1/100:=(hwU.trans (min_le_left _ _))
  have hwi:w≤actualOldHistUniformHWidth432 J κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwo:w≤actualOldHistUniformHWidth432 K κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hwp:w≤actualOldHistUniformPrincipalWidth432 K κmin:=by linarith
  have hG:0≤G:=(actualOldHistUniformGhatUpperPositive432 J κmin hmin).le.trans (le_max_left _ _)
  have hg:0<g:=div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)
  have hv:0<v:=div_pos (actualOldHistUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
  have hH:0≤H:=by
    have hm:=actualHistUniformPrincipalmPositive432 J
    have hhl:=actualOldHistUniformHRealLowerPositive432 J κmin hmin
    exact (show 0≤actualOldHistUniformMetricUpper432 J κmin by unfold actualOldHistUniformMetricUpper432;positivity).trans (le_max_left _ _)
  have hHs:0≤Hs:=(actualOldHistUniformHScalarUpperPositive432 K κmin hmin).le
  have hSp:0≤Sp:=by unfold Sp;positivity
  have hLine:4*w≤actualHistPrincipalLineLowerConst432:=by
    unfold actualHistPrincipalLineLowerConst432
    apply (le_div_iff₀ (by positivity:0<3*Real.pi)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show Real.pi≤4 from Real.pi_lt_four.le) hw.le]
  have hxp:∀i,|(p i).re|≤3*Real.pi/2:=by intro i; linarith [(hp i).1,Real.pi_gt_three]
  have hyp:∀i,|(p i).im|≤w:=fun i=>(hp i).2.le
  have hnp:∀i,‖p i‖≤6:=actualOldNativeThinBoxNorm432 w hw0 p hp
  have hak:∀l:HistAlias step.L,histAliasMomentum step.L p l∈actualHistoryComplexBox432 w:=
    fun l=>actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l
  have hOpen:∀q∈actualHistoryComplexBox432 w,q∈actualHistoryUniformOpenBox432:=by
    intro q hq
    rw [←actualHistoryUniformBoxEq432]
    exact actualOldNativeThinBoxMono432 w (1/100) hw0 q hq
  have hGhat:∀l:HistAlias step.L,∀i,‖S.Ghat (histAliasMomentum step.L p l) i‖≤G:=by
    intro l i
    exact (actualOldDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ
      (histAliasMomentum step.L p l) (hOpen _ (hak l)) i).trans (le_max_left _ _)
  have hGout:∀i,‖O.Ghat p i‖≤G:=by
    intro i
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact (actualOldDiagonalHistoryUniformGhatUpper432 K (steps++[step]) hAO hK1 κmin hmin hκO
      p (hOpen p hp) i).trans (le_max_right _ _)
  have hGlo:∀i,g≤‖O.Ghat p i‖:=by
    intro i
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact (hoGlo p (actualOldNativeThinBoxMono432 w _ hwp p hp)).2.2 i
  have hHi:∀l:HistAlias step.L,∀i j,‖actualRegularHsymbol S (histAliasMomentum step.L p l) i j‖≤H:=by
    intro l i j
    unfold actualRegularHsymbol
    rw [Matrix.diagonal_apply]
    split
    · exact ((actualOldDiagonalHistoryUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ
        (histAliasMomentum step.L p l) (actualOldNativeThinBoxMono432 w _ hwi _ (hak l)) _).2).trans (le_max_left _ _)
    · simpa using hH
  have hHo:∀i j,‖actualRegularHsymbol O p i j‖≤H:=by
    intro i j
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    unfold actualRegularHsymbol
    rw [Matrix.diagonal_apply]
    split
    · exact ((actualOldDiagonalHistoryUniformMetricEntryBounds432 K (steps++[step]) hAO hK1 κmin hmin hκO
        p (actualOldNativeThinBoxMono432 w _ hwo p hp) _).2).trans (le_max_right _ _)
    · simpa using hH
  have hHsI:∀l:HistAlias step.L,v≤‖actualRegularHscalar S (histAliasMomentum step.L p l)‖:=fun l=>
    hiS _ (actualOldNativeThinBoxMono432 w _ hwi _ (hak l))
  have hHsO:‖actualRegularHscalar O p‖≤Hs:=by
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryUniformHscalarUpper432 K (steps++[step]) hAO hK1 κmin hmin hκO p (actualOldNativeThinBoxMono432 w _ hwp p hp)
  have hS:‖O.s p‖≤Sp:=by
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryUniformSUpper432 (steps++[step]) p (actualHistoryUniformOpenInside432 p (hOpen p hp))
  exact actualOldNativeTBeforeLAliasBound432 steps step hOdd hK1 p l w G g H Hs v Sp κmin
    hw.le hw0 hLine hG hg hH hHs hv hSp hmin hκs hxp hyp hnp hGhat hGout hGlo hHi hHo hHsI hHsO hS a b

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeHistorySnoc432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTUniformOldHistory432
