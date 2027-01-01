import ActualOldFineComplementUniformBoxCap432
import ActualOldFineComplementAnalytic432
import ActualOldFineComplementHarmonic432
import ActualOldFineComplementZeroLipschitz432
import ActualOldFineComplementRealMomentum432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix Matrix.Norms.Elementwise
def actualOldFineComplementRealConst432(J K:ℕ)(κmin w:ℝ):ℝ:=
  8*actualOldFineComplementBoxConst432 J K κmin w/w*(3*Real.pi/2)
theorem actualOldFineComplementUniformRealCap432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hbox:∀i,|(p i).re|≤Real.pi)(l:HistAlias step.L)(a:HistThree)(b:HistTwo):
    ‖actualOrdinaryFineComplement432 (actualOldDiagonalHistory432 steps) step p l a b‖≤
      actualOldFineComplementRealConst432 J step.J κmin w/(step.L:ℝ)^3*
        actualHistAliasWeight432 step.L (step.J-1) l*Real.sqrt (actualHistQNormSq432 p):=by
  let f:=fun q=>actualOrdinaryFineComplement432 (actualOldDiagonalHistory432 steps) step q l a b
  let M:=actualOldFineComplementBoxConst432 J step.J κmin w/(step.L:ℝ)^3*
    actualHistAliasWeight432 step.L (step.J-1) l
  have hM:0≤M:=by
    have h:0<actualOldHistUniformMetricLower432 J κmin:=actualOldHistUniformMetricLowerPositive432 J κmin hmin
    have hL0:0<(step.L:ℝ):=by exact_mod_cast step.hL
    dsimp [M,actualOldFineComplementBoxConst432,actualHistAliasWeight432]
    positivity
  have hA':∀q∈actualHistoryComplexBox432 w,AnalyticAt ℂ f q:=by
    intro q hq
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (actualOldFineComplementAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU q hq l)) a)) b
  have hB:∀q∈actualHistoryComplexBox432 w,‖f q‖≤M:=
    fun q hq=>actualOldFineComplementUniformBoxCap432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU q hq l a b
  have h0:f 0=0:=by dsimp [f];rw [actualOldFineComplementHarmonic432 _ _ (by omega)];rfl
  have hp':p∈actualHistoryComplexBox432 (w/2):=fun i=>⟨(hbox i).trans_lt (by linarith),(by simp [(hp i).1];positivity)⟩
  calc
    _≤(8*M/w)*‖p‖:=actualOldFineComplementZeroLipschitz432 f w M hw hM hA' hB h0 p hp'
    _≤(8*M/w)*((3*Real.pi/2)*Real.sqrt (actualHistQNormSq432 p)):=
      mul_le_mul_of_nonneg_left (actualOldFineComplementRealMomentum432 p hp hbox) (by positivity)
    _=_:=by dsimp [M,actualOldFineComplementRealConst432];ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementUniformRealCap432
