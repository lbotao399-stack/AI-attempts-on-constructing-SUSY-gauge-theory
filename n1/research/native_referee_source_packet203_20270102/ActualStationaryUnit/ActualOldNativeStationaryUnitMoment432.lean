import ActualOldUniformModifiedMetric432
import ActualOldModifiedReality432
import ActualPhysicalSymbolCoverFourier432
import ActualOldScalarCoverRebind432
/-! Original ordinary stationary scalar unit-action Jcl.  Its unit
quadratic moment is the zero Fourier coefficient SUM of the actual
modified old history symbol, not a separately fitted metric moment.
We use the physical [-π,π]^4 cover, the true ordinary history seam,
reality and uniform holomorphic strip. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Set
theorem actualOldNativeStationaryHmodZero432 (steps:List ActualOrdinaryHistoryStep)(σ:ℝ):
    actualModifiedH (actualOldDiagonalHistory432 steps) σ 0=1:=by
  have hD:histDnext 2 (0:HistMomentum)=0:=by
    ext i j
    simp [histDnext,histQ]
  have hH:=actualRegularHAtZero (actualOldDiagonalHistory432 steps) (actualOldHistoryNormalized432 steps)
  simp [actualModifiedH,actualModifiedHinv,hH,hD,histDnextStar]
def actualOldNativeStationaryMetricReal432 (steps:List ActualOrdinaryHistoryStep)(σ:ℝ)(p:Momentum):
    Matrix HistTwo HistTwo ℂ:=
  actualModifiedH (actualOldDiagonalHistory432 steps) σ (fun i=>(p i:ℂ))
def actualOldNativeStationaryUnitCoeff432 (steps:List ActualOrdinaryHistoryStep)(σ:ℝ)(z:LiftVector)(i j:HistTwo):ℝ:=
  (1/2:ℝ)*actualPhysicalFourierCoefficient (actualOldNativeStationaryMetricReal432 steps σ) z i j

theorem actualOldNativeStationaryUnitMoment432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hAd:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ)(i j:HistTwo):
    Summable (fun z:LiftVector=>|actualOldNativeStationaryUnitCoeff432 steps σ z i j|) ∧
      (∑'z:LiftVector,actualOldNativeStationaryUnitCoeff432 steps σ z i j)=
        if i=j then 1/2 else 0:=by
  let S:=actualOldDiagonalHistory432 steps
  let F:=actualModifiedH S σ
  let w:=actualOldHistUniformModifiedWidth432 J κmin σ
  let C:=actualOldHistUniformModifiedEntryUpper432 J κmin σ
  let E:=fun (p:Momentum)=>(fun a=>(p a:ℂ):HistMomentum)
  let f:=fun p:Momentum=>F (E p) i j
  have hE:Continuous E:=by unfold E;fun_prop
  obtain ⟨hw,hF⟩:=actualOldDiagonalHistoryUniformModifiedMetric432 J steps hAd hJ κmin hmin hκ σ hσ
  have hM:=actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hAd hJ κmin hmin hκ
  have hwH:w≤actualOldHistUniformHWidth432 J κmin:=by
    unfold w actualOldHistUniformModifiedWidth432 actualHistoryUniformShrinkWidth432
    exact (min_le_left _ _).trans (by linarith [hM.1])
  have hmem:∀p∈physicalMomentumBox,E p∈actualHistoryComplexBox432 w:=by
    intro p hp a
    exact ⟨by change |p a|<Real.pi+w;have h:=abs_le.mpr (hp a);linarith,
      by simpa [E] using hw⟩
  have hp0: (0:Momentum)∈physicalMomentumBox:=by
    intro a; simp [Real.pi_pos.le]
  have hC:0≤C:=(norm_nonneg _).trans ((hF (E 0) (hmem 0 hp0)).2 i j)
  have hA:DifferentiableOn ℂ (fun p=>F p i j) (actualHistoryComplexBox432 w):=by
    intro p hp
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hF p hp).1) i)) j).differentiableAt.differentiableWithinAt
  have hSmall:∀p∈actualHistoryComplexBox432 w,p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=by
    intro p hp a
    exact ⟨(hp a).1.trans_le (by linarith),(hp a).2.trans_le hwH⟩
  have hS:ActualPhysicalScalarLocalSeam432 (fun p=>F p i j) w:=by
    intro p a hp hq
    exact congrArg (fun M:Matrix HistTwo HistTwo ℂ=>M i j)
      (actualModifiedHistoryHSeamFromRegular432 S σ p (Pi.single a 1)
        (hM.2.2.2 p a (hSmall p hp) (hSmall _ hq)))
  have hc:ContinuousOn f physicalMomentumBox:=hA.continuousOn.comp hE.continuousOn hmem
  have hSeam:ActualPhysicalSymbolCoordSeam432 f:=by
    intro p q hp hq a hrest ha
    have he:E q=actualHistoryMomentumTranslate432 (E p) (Pi.single a 1):=by
      funext k
      by_cases hk:k=a
      · subst k; simp [E,ha,actualHistoryMomentumTranslate432,Complex.ofReal_add,Complex.ofReal_mul]
      · simp [E,hrest k hk,actualHistoryMomentumTranslate432,Pi.single_eq_of_ne hk]
    change F (E q) i j=F (E p) i j
    rw [he]
    exact hS _ a (hmem p hp) (he ▸ hmem q hq)
  have hR:∀p∈physicalMomentumBox,f (-p)=star (f p):=by
    intro p hp
    have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hAd s hs).1
    have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hAd s hs).2.1; omega
    have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
    have hpR:ActualHistoryRealCube432 (E p):=by
      intro a
      exact ⟨by simp [E],by change |p a|<2*Real.pi; have h:=abs_le.mpr (hp a);linarith [Real.pi_pos]⟩
    change F (E (-p)) i j=star (F (E p) i j)
    rw [show E (-p)=-E p by funext a;simp [E]]
    exact congrArg (fun M:Matrix HistTwo HistTwo ℂ=>M i j)
      (actualOldHistoryModifiedHReality432 steps hOdd hL hκ0 σ hσ (E p) hpR)
  have hAbs:Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432 f z).re|):=
    actualPhysicalScalarCoverAbsFromBox432 (fun p=>F p i j) (w/2) w C
      (by positivity) (by linarith) hC hA hS (fun p hp=>(hF p hp).2 i j)
  let p0:ActualPhysicalClosedMomentum432:=⟨0,hp0⟩
  have hSum:=actualPhysicalSymbolFourierHasSum432 f hc hSeam hR hAbs p0
  have hZero:f 0=if i=j then 1 else 0:=by
    change F (E 0) i j=_
    rw [show E 0=(0:HistMomentum) by funext a;simp [E]]
    change actualModifiedH (actualOldDiagonalHistory432 steps) σ 0 i j=_
    rw [actualOldNativeStationaryHmodZero432]
    simp [Matrix.one_apply]
  have hEq:∀z:LiftVector,(actualPhysicalScalarComplexCoeff432 f z).re=
      actualPhysicalFourierCoefficient (actualOldNativeStationaryMetricReal432 steps σ) z i j:=by intro z;rfl
  have hSumC:HasSum (fun z:LiftVector=>(actualPhysicalFourierCoefficient (actualOldNativeStationaryMetricReal432 steps σ) z i j:ℂ))
      (if i=j then (1:ℂ) else 0):=by
    simpa only [p0,hZero,hEq,dotLift,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using hSum
  have hAbs2:Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient (actualOldNativeStationaryMetricReal432 steps σ) z i j|):=by simpa only [hEq] using hAbs
  refine ⟨?_,?_⟩
  · simp only [actualOldNativeStationaryUnitCoeff432,abs_mul,show |(1/2:ℝ)|=1/2 by norm_num]
    exact hAbs2.mul_left _
  · have hr:HasSum (fun z:LiftVector=>actualPhysicalFourierCoefficient (actualOldNativeStationaryMetricReal432 steps σ) z i j)
      (if i=j then (1:ℝ) else 0):=by
        have HH:=Complex.reCLM.hasSum hSumC
        simpa only [Complex.reCLM_apply,Complex.ofReal_re,apply_ite,Complex.one_re,Complex.zero_re] using HH
    rw [show (fun z:LiftVector=>actualOldNativeStationaryUnitCoeff432 steps σ z i j) =
      fun z=> (1/2:ℝ)*actualPhysicalFourierCoefficient (actualOldNativeStationaryMetricReal432 steps σ) z i j by rfl,
      tsum_mul_left,hr.tsum_eq]
    split <;> simp_all
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryHmodZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryUnitMoment432
