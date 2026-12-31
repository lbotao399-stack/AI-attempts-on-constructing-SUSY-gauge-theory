import ActualOrdinaryBareUniformHScalarComplex432
import ActualRegularHistoryComplexLocalSeam432
import ActualHistoryUniformMetric432

/-! Actual ordinary-only regular H final common complex box and
literal local physical seam. Neither arbitrary H positivity nor
a hard-two initial history is imported as the actual row. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def ActualBareRegularHistoryHLocalSeam432 (steps:List ActualOrdinaryHistoryStep)(w:ℝ):Prop:=
  ∀p axis,p∈actualHistoryComplexBox432 w →
    actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w →
    actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps)
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
    actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p

/-- Actual complex seam from B1 true real physical seam and
actual pointwise analytic box. No abstract periodic metric input. -/
theorem actualBareRegularHistoryHLocalSeamFromActual432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(w:ℝ)(hw:0<w)(hwidth:w<Real.pi)
    (hA:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps)) p):
    ActualBareRegularHistoryHLocalSeam432 steps w:=by
  intro p axis hp hq
  let a:=actualHistorySeamLower432 w
  let b:=actualHistorySeamUpper432 w axis
  let H:=actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps)
  let d:ActualHistoryIntShift432:=Pi.single axis 1
  have hab:∀i,a i<b i:=by
    intro i
    by_cases hi:i=axis <;>
      simp [a,b,actualHistorySeamLower432,actualHistorySeamUpper432,hi] <;>
      linarith [Real.pi_pos]
  have hmem:∀q∈actualHistoryOpenRectBox432 a b w,
    q∈actualHistoryComplexBox432 w ∧
      actualHistoryMomentumTranslate432 q d∈actualHistoryComplexBox432 w:=
    fun q hq=>(actualHistorySeamBoxEq432 w hw axis q).mp hq
  have hpbox:p∈actualHistoryOpenRectBox432 a b w:=
    (actualHistorySeamBoxEq432 w hw axis p).mpr ⟨hp,hq⟩
  ext I J
  let f:=fun q:HistMomentum=>H q I J
  let g:=fun q:HistMomentum=>H (actualHistoryMomentumTranslate432 q d) I J
  have hf:AnalyticOnNhd ℂ f (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA q (hmem q hq).1)) I)) J
  have hg:AnalyticOnNhd ℂ g (actualHistoryOpenRectBox432 a b w):=by
    intro q hq
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (hA _ (hmem q hq).2)) I)) J).comp (actualHistoryMomentumTranslateAnalyticAt432 d q)
  have hReal:∀q∈actualHistoryOpenRectBox432 a b w,(∀i,(q i).im=0)→f q=g q:=by
    intro q hq hRe
    have hr:ActualHistoryRealCube432 q:=by
      intro i
      exact ⟨hRe i,((hmem q hq).1 i).1.trans_lt (by linarith)⟩
    have hr':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 q d):=by
      intro i
      constructor
      · simp [actualHistoryMomentumTranslate432,Complex.mul_im,hRe i]
      · exact ((hmem q hq).2 i).1.trans_lt (by linarith)
    have h:=actualOrdinaryBareRealMetricSeam432 steps hL hκ q axis hr hr'
    exact congrArg (fun B=>B I J) h.symm
  exact (actualHistoryFourAxisBoxIdentity432 f g a b w hab hw hf hg hReal hpbox).symm

def actualBareUniformMetricUpper432 (J:ℕ)(κmin:ℝ):ℝ:=
  1/((actualBareUniformHRealLower432 J κmin/2)*(actualHistUniformPrincipalm432 J/2)^2)

def actualBareUniformMetricLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  1/(actualBareUniformHScalarUpper432 J κmin*(actualBareUniformGhatUpper432 J κmin)^2)

theorem actualBareUniformHScalarUpperPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualBareUniformHScalarUpper432 J κmin:=by
  have hm:=actualHistUniformPrincipalmPositive432 J
  have hR:0≤actualBareUniformRemainderConst432 J κmin:=by
    have hC:=actualHistAliasPullConstantNonnegative432 J
    unfold actualBareUniformRemainderConst432 actualHistNoisePullCap432
    positivity
  unfold actualBareUniformHScalarUpper432
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

theorem actualOrdinaryBareUniformMetricAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ):
    0<actualBareUniformHWidth432 J κmin∧
    actualBareUniformHWidth432 J κmin<Real.pi∧
    (∀p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin),
      AnalyticAt ℂ (actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps)) p)∧
    ActualBareRegularHistoryHLocalSeam432 steps (actualBareUniformHWidth432 J κmin):=by
  obtain ⟨hw,hw',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hL1:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hmp:0<actualHistUniformPrincipalm432 J/2:=div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)
  have hmh:0<actualBareUniformHRealLower432 J κmin/2:=div_pos (actualBareUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
  have hwp:actualBareUniformHWidth432 J κmin<Real.pi:=by linarith [Real.pi_gt_three]
  have hAnal:∀p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin),
      AnalyticAt ℂ (actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps)) p:=by
    intro p hp
    have hSmall:∀q∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin),
        q∈actualHistoryComplexBox432 (actualBareUniformPrincipalWidth432 J κmin):=by
      intro q hq i
      exact ⟨(hq i).1.trans_le (by linarith),(hq i).2.trans_le (by linarith)⟩
    have hpNeg:(-p)∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin):=by
      intro i; simpa using hp i
    have hOpen:∀q∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin),
        q∈actualHistoryUniformOpenBox432:=by
      intro q hq
      rw [←actualHistoryUniformBoxEq432]
      intro i
      exact ⟨(hq i).1.trans_le (by linarith),(hq i).2.trans_le (by linarith)⟩
    apply actualRegularHistoryHsymbolAnalyticAt432
    · exact actualOrdinaryBareHistoryUniformPoleAnalytic432 steps hL p (actualHistoryUniformOpenInside432 p (hOpen p hp))
    · exact actualOrdinaryBareHistoryUniformPoleAnalytic432 steps hL (-p) (actualHistoryUniformOpenInside432 (-p) (hOpen (-p) hpNeg))
    · exact mul_ne_zero (norm_pos_iff.mp (hmp.trans_le (hP p (hSmall p hp)).1))
        (norm_pos_iff.mp (hmp.trans_le (hP (-p) (hSmall (-p) hpNeg)).1))
    · intro i; exact norm_pos_iff.mp (hmp.trans_le ((hP p (hSmall p hp)).2.1 i))
    · intro i; exact norm_pos_iff.mp (hmp.trans_le ((hP p (hSmall p hp)).2.2 i))
    · exact norm_pos_iff.mp (hmh.trans_le (hH p hp))
  exact ⟨hw,hwp,hAnal,actualBareRegularHistoryHLocalSeamFromActual432 steps hL1 hκ0
    (actualBareUniformHWidth432 J κmin) hw hwp hAnal⟩

theorem actualOrdinaryBareUniformMetricEntryBounds432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin))
    (I:HistFace 2):
    actualBareUniformMetricLower432 J κmin≤‖actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) p I‖∧
      ‖actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) p I‖≤actualBareUniformMetricUpper432 J κmin:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let m:=actualHistUniformPrincipalm432 J/2
  let h:=actualBareUniformHRealLower432 J κmin/2
  let G:=actualBareUniformGhatUpper432 J κmin
  let H:=actualBareUniformHScalarUpper432 J κmin
  have hm:0<m:=div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)
  have hh:0<h:=div_pos (actualBareUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
  have hG:0<G:=actualBareUniformGhatUpperPositive432 J κmin hmin
  have hHmax:0<H:=actualBareUniformHScalarUpperPositive432 J κmin hmin
  obtain ⟨hw,hw',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hpV:p∈actualHistoryComplexBox432 (actualBareUniformPrincipalWidth432 J κmin):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hOpen:p∈actualHistoryUniformOpenBox432:=by
    rw [←actualHistoryUniformBoxEq432]
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hLowG:m^2≤‖∏j∈I.val,S.Ghat p j‖:=by
    rw [norm_prod,←show (∏j∈I.val,m)=m^2 by simp [I.property]]
    exact Finset.prod_le_prod (fun _ _=>hm.le) (fun j _=>(hP p hpV).2.2 j)
  have hHighG:‖∏j∈I.val,S.Ghat p j‖≤G^2:=by
    rw [norm_prod,←show (∏j∈I.val,G)=G^2 by simp [I.property]]
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>
      actualOrdinaryBareUniformGhatUpper432 J steps hA hJ κmin hmin hκ p hOpen j)
  have hLow:h*m^2≤‖actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j)‖:=by
    rw [norm_mul]
    exact mul_le_mul (hH p hp) hLowG (by positivity) (norm_nonneg _)
  have hHigh:‖actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j)‖≤H*G^2:=by
    rw [norm_mul]
    exact mul_le_mul (actualOrdinaryBareUniformHscalarUpper432 J steps hA hJ κmin hmin hκ p hpV)
      hHighG (norm_nonneg _) hHmax.le
  have hPos:0<‖actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j)‖:=
    (show 0<h*m^2 by positivity).trans_le hLow
  change _≤‖1/(actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j))‖ ∧ ‖1/(actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j))‖≤_
  rw [norm_div,norm_one]
  exact ⟨one_div_le_one_div_of_le hPos hHigh,
    one_div_le_one_div_of_le (by positivity) hLow⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformMetricEntryBounds432
