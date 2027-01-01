import ActualHistoryUniformHScalarComplex432
import ActualRegularHistoryComplexLocalSeam432

/-! Final literal regular H: actual uniform before-L complex
analyticity, entry upper and lower, real positivity and
local physical periodic seam. No generic H bound assumption. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualHistUniformMetricUpper432 (J:ℕ)(κmin:ℝ):ℝ:=
  1/((actualHistUniformHRealLower432 J κmin/2)*(actualHistUniformPrincipalm432 J/2)^2)

def actualHistUniformMetricLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  1/(actualHistUniformHScalarUpper432 J κmin*(actualHistUniformGhatUpper432 J κmin)^2)

theorem actualHistUniformHScalarUpperPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualHistUniformHScalarUpper432 J κmin:=by
  have hm:=actualHistUniformPrincipalmPositive432 J
  have hR:0≤actualHistUniformRemainderConst432 J κmin:=by
    have hC:=actualHistAliasPullConstantNonnegative432 J
    unfold actualHistUniformRemainderConst432 actualHistNoisePullCap432
    positivity
  unfold actualHistUniformHScalarUpper432
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

theorem actualDiagonalHistoryUniformMetricAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ):
    0<actualHistUniformHWidth432 J κmin∧
    actualHistUniformHWidth432 J κmin<Real.pi∧
    (∀p∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin),
      AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p)∧
    ActualRegularHistoryHLocalSeam432 steps (actualHistUniformHWidth432 J κmin):=by
  obtain ⟨hw,hw',hH⟩:=actualDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hL1:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hmp:0<actualHistUniformPrincipalm432 J/2:=div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)
  have hmh:0<actualHistUniformHRealLower432 J κmin/2:=div_pos (actualHistUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
  have hwp:actualHistUniformHWidth432 J κmin<Real.pi:=by linarith [Real.pi_gt_three]
  have hAnal:∀p∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin),
      AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p:=by
    intro p hp
    have hSmall:∀q∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin),
        q∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin):=by
      intro q hq i
      exact ⟨(hq i).1.trans_le (by linarith),(hq i).2.trans_le (by linarith)⟩
    have hpNeg:(-p)∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin):=by
      intro i; simpa using hp i
    have hOpen:∀q∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin),
        q∈actualHistoryUniformOpenBox432:=by
      intro q hq
      rw [←actualHistoryUniformBoxEq432]
      intro i
      exact ⟨(hq i).1.trans_le (by linarith),(hq i).2.trans_le (by linarith)⟩
    apply actualRegularHistoryHsymbolAnalyticAt432
    · exact actualDiagonalHistoryUniformPoleAnalytic432 steps hL p (actualHistoryUniformOpenInside432 p (hOpen p hp))
    · exact actualDiagonalHistoryUniformPoleAnalytic432 steps hL (-p) (actualHistoryUniformOpenInside432 (-p) (hOpen (-p) hpNeg))
    · exact mul_ne_zero (norm_pos_iff.mp (hmp.trans_le (hP p (hSmall p hp)).1))
        (norm_pos_iff.mp (hmp.trans_le (hP (-p) (hSmall (-p) hpNeg)).1))
    · intro i; exact norm_pos_iff.mp (hmp.trans_le ((hP p (hSmall p hp)).2.1 i))
    · intro i; exact norm_pos_iff.mp (hmp.trans_le ((hP p (hSmall p hp)).2.2 i))
    · exact norm_pos_iff.mp (hmh.trans_le (hH p hp))
  exact ⟨hw,hwp,hAnal,actualRegularHistoryHLocalSeamFromActual432 steps hL1 hκ0
    (actualHistUniformHWidth432 J κmin) hw hwp hAnal⟩

theorem actualDiagonalHistoryUniformMetricEntryBounds432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin))
    (I:HistFace 2):
    actualHistUniformMetricLower432 J κmin≤‖actualRegularHentry (actualDiagonalHistory steps) p I‖∧
      ‖actualRegularHentry (actualDiagonalHistory steps) p I‖≤actualHistUniformMetricUpper432 J κmin:=by
  let S:=actualDiagonalHistory steps
  let m:=actualHistUniformPrincipalm432 J/2
  let h:=actualHistUniformHRealLower432 J κmin/2
  let G:=actualHistUniformGhatUpper432 J κmin
  let H:=actualHistUniformHScalarUpper432 J κmin
  have hm:0<m:=div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)
  have hh:0<h:=div_pos (actualHistUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
  have hG:0<G:=actualHistUniformGhatUpperPositive432 J κmin hmin
  have hHmax:0<H:=actualHistUniformHScalarUpperPositive432 J κmin hmin
  obtain ⟨hw,hw',hH⟩:=actualDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hpV:p∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin):=by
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
      actualDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ p hOpen j)
  have hLow:h*m^2≤‖actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j)‖:=by
    rw [norm_mul]
    exact mul_le_mul (hH p hp) hLowG (by positivity) (norm_nonneg _)
  have hHigh:‖actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j)‖≤H*G^2:=by
    rw [norm_mul]
    exact mul_le_mul (actualDiagonalHistoryUniformHscalarUpper432 J steps hA hJ κmin hmin hκ p hpV)
      hHighG (norm_nonneg _) hHmax.le
  have hPos:0<‖actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j)‖:=
    (show 0<h*m^2 by positivity).trans_le hLow
  change _≤‖1/(actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j))‖ ∧ ‖1/(actualRegularHscalar S p*(∏j∈I.val,S.Ghat p j))‖≤_
  rw [norm_div,norm_one]
  exact ⟨one_div_le_one_div_of_le hPos hHigh,
    one_div_le_one_div_of_le (by positivity) hLow⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformMetricAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformMetricEntryBounds432
