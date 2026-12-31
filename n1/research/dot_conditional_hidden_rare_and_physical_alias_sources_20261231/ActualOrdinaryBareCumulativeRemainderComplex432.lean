import ActualOrdinaryBareUniformPoleAnalytic432
import ActualHistoryCumulativeFormulaComplexEq432

/-! Literal ordinary-only cumulative remainder, with no hard-two
regular or covariance factor. Transfer the true real-punctured
formula to the regular complex box. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
def actualBareCumulativeRemainderValue432 (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4):ℂ:=
  let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
  let hC:0<C.base.width:=by
    rw [actualDiagonalHistoryCovStateBase432]
    exact (actualOrdinaryBareCumulativePrincipal432 steps).pos
  actualHistCumulativeNonprincipalPull432 C.base hC actualOrdinaryBarePoleSplit432.Gmer p i+
    actualHistNoiseValue432 C.noise p i

theorem actualBareCumulativeRemainderValueAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4):
    AnalyticAt ℂ (fun q=>actualBareCumulativeRemainderValue432 steps q i) p:=by
  let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
  have hBase:C.base=actualHistCumulative432 steps:=actualDiagonalHistoryCovStateBase432 steps
  have hPos:0<C.base.width:=hBase.symm ▸ (actualOrdinaryBareCumulativePrincipal432 steps).pos
  have hOdd:C.base.width%2=1:=hBase.symm ▸ actualHistCumulativeWidthOdd432 steps hL
  have hBox:∀q,AnalyticAt ℂ C.base.box q:=by rw [hBase]; exact actualHistCumulativeBoxAnalyticAt432 steps
  have hNoise:∀n∈C.noise,∀q,AnalyticAt ℂ n.1.box q:=by
    intro n hn q
    obtain ⟨pre,s,tail,he,rfl⟩:=actualHistNoiseSuffixWitness432 steps n hn
    exact actualHistCumulativeBoxAnalyticAt432 tail q
  have hNon:∀l∈Finset.univ.erase (histPrincipalAlias C.base.width hPos),
      AnalyticAt ℂ (fun q=>actualOrdinaryBarePoleSplit432.Gmer q i) (histAliasMomentum C.base.width p l):=by
    intro l hl
    have hD:=actualHistNormalizedAliasDenominator432 1 C.base.width (by decide) hOdd p l
      (Finset.mem_erase.mp hl).1 (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
    have hDpos:0<‖(1:ℂ)^2*histDelta (histScale 1 (histAliasMomentum C.base.width p l))‖:=
      (show 0<(1+actualHistAliasSquare432 C.base.width l)/(288*(C.base.width:ℝ)^2) by positivity).trans_le hD
    have hSafe:actualOrdinaryBarePoleSplit432.s (histAliasMomentum C.base.width p l)≠0:=by
      have hn:=norm_pos_iff.mp hDpos
      simpa [actualOrdinaryBarePoleSplit432,histScale] using hn
    exact actualHistoryGmerAnalyticAt432 _ _ (actualOrdinaryBarePoleAnalyticAt432 _) hSafe i
  change AnalyticAt ℂ (fun q=>actualHistCumulativeNonprincipalPull432 C.base hPos
    actualOrdinaryBarePoleSplit432.Gmer q i+actualHistNoiseValue432 C.noise q i) p
  exact (actualHistCumulativeNonprincipalAnalyticAt432 C.base hPos hBox _ p i hNon).add
    (actualHistNoiseValueAnalyticAt432 C.noise hNoise p i)

/-- Real harmonic equality obtained as a limit of true real
punctured coarse momenta, without evaluating Gmer at zero. -/
theorem actualBareCumulativeRemainderZeroEq432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (hκ:∀s∈steps,0<s.κ)(i:Fin 4):
    (actualOrdinaryBareDiagonalHistory432 steps).rem 0 i=actualBareCumulativeRemainderValue432 steps 0 i:=by
  let line:ℝ→HistMomentum:=fun t=>Pi.single (0:Fin 4) (t:ℂ)
  let f:ℝ→ℂ:=fun t=>(actualOrdinaryBareDiagonalHistory432 steps).rem (line t) i
  let g:ℝ→ℂ:=fun t=>actualBareCumulativeRemainderValue432 steps (line t) i
  have hc:Continuous line:=by
    apply continuous_pi
    intro i
    by_cases hi:i=0
    · subst i; simpa [line] using Complex.continuous_ofReal
    · simpa [line,Pi.single_apply,hi] using (continuous_const:Continuous (fun _:ℝ=>(0:ℂ)))
  have hf:ContinuousOn f (Set.Icc 0 1):=by
    intro t ht
    exact (((actualOrdinaryBareHistoryUniformPoleAnalytic432 steps hL (line t)
      (actualHistoryUniformOpenInside432 _ (actualHistoryAxisLineInside432 t ht))).rem i).continuousAt.comp
        hc.continuousAt).continuousWithinAt
  have hg:ContinuousOn g (Set.Icc 0 1):=by
    intro t ht
    exact ((actualBareCumulativeRemainderValueAnalyticAt432 steps hL (line t)
      (actualHistoryUniformOpenInside432 _ (actualHistoryAxisLineInside432 t ht)) i).continuousAt.comp
        hc.continuousAt).continuousWithinAt
  have he:EqOn f g (Set.Ioc 0 1):=by
    intro t ht
    have ht':t∈Set.Icc (0:ℝ) 1:=⟨ht.1.le,ht.2⟩
    have hP:ActualHistoryRealPuncture432 (line t):=by
      constructor
      · exact actualHistoryAxisLineReal432 t
      · refine ⟨0,?_⟩
        intro hq
        have hz:line t 0=0:=
          (actualHistoryQZeroCoordinate432 (line t)
            (actualHistoryUniformRealInside432 _ (actualHistoryAxisLineInside432 t ht')
              (actualHistoryAxisLineReal432 t)) 0).mp hq
        simp [line] at hz
        exact ht.1.ne' hz
    exact actualOrdinaryBareCumulativeRemainder432 steps hL hκ (line t) hP i
  have he' : EqOn f g (Set.Icc 0 1):=
    he.of_subset_closure hf hg Set.Ioc_subset_Icc_self (by
      rw [closure_Ioc (by norm_num : (0:ℝ)≠1)])
  simpa [f,g,line] using he' (show (0:ℝ)∈Set.Icc 0 1 by simp)

theorem actualBareCumulativeRemainderComplexEq432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (hκ:∀s∈steps,0<s.κ)(p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    (actualOrdinaryBareDiagonalHistory432 steps).rem p i=actualBareCumulativeRemainderValue432 steps p i:=by
  let f:=fun q:HistMomentum=>(actualOrdinaryBareDiagonalHistory432 steps).rem q i
  let g:=fun q:HistMomentum=>actualBareCumulativeRemainderValue432 steps q i
  have hf:AnalyticOnNhd ℂ f actualHistoryUniformOpenBox432:=by
    intro q hq
    exact (actualOrdinaryBareHistoryUniformPoleAnalytic432 steps hL q
      (actualHistoryUniformOpenInside432 q hq)).rem i
  have hg:AnalyticOnNhd ℂ g actualHistoryUniformOpenBox432:=by
    intro q hq
    exact actualBareCumulativeRemainderValueAnalyticAt432 steps hL q
      (actualHistoryUniformOpenInside432 q hq) i
  have hRe:∀q∈actualHistoryUniformOpenBox432,(∀j,(q j).im=0)→f q=g q:=by
    intro q hq hreal
    rcases actualHistoryUniformZeroOrPuncture432 q hq hreal with rfl|hP
    · exact actualBareCumulativeRemainderZeroEq432 steps hL hκ i
    · exact actualOrdinaryBareCumulativeRemainder432 steps hL hκ q hP i
  exact actualHistoryFourAxisBoxIdentity432 f g _ _ (1/100) (by
    intro i; dsimp; linarith [Real.pi_pos]) (by norm_num) hf hg hRe hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareCumulativeRemainderComplexEq432
