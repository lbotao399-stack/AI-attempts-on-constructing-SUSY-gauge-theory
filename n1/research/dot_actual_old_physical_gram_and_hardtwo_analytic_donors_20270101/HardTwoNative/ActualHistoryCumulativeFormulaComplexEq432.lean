import ActualHistoryCumulativeFormulaAnalytic432

/-! Exact actual recursive rem equals cumulative regular
formula on one fixed complex open physical box. Prove real
punctured identity first, continuity at harmonic zero, then
the actual four-axis rectangle identity theorem. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set

def actualHistoryUniformOpenBox432:Set HistMomentum:=
  actualHistoryOpenRectBox432 (fun _=>-Real.pi-1/100) (fun _=>Real.pi+1/100) (1/100)

theorem actualHistoryUniformOpenInside432 (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432):
    ActualHistoryNumericalCube432 p:=by
  intro i
  have h:=hp i
  unfold actualHistoryComplexRectangle432 at h
  exact ⟨(abs_lt.mpr ⟨by linarith [h.1],h.2.1⟩).le,
    (abs_lt.mpr ⟨h.2.2.1,h.2.2.2⟩).le⟩

theorem actualHistoryUniformRealInside432 (p:HistMomentum)
    (hp:p∈actualHistoryUniformOpenBox432)(hr:∀i,(p i).im=0):
    ActualHistoryRealCube432 p:=by
  intro i
  exact ⟨hr i,((actualHistoryUniformOpenInside432 p hp i).1).trans_lt
    (by linarith [Real.pi_gt_three])⟩

theorem actualHistoryUniformZeroOrPuncture432 (p:HistMomentum)
    (hp:p∈actualHistoryUniformOpenBox432)(hr:∀i,(p i).im=0):
    p=0 ∨ ActualHistoryRealPuncture432 p:=by
  by_cases h:∃i,histQ p i≠0
  · exact Or.inr ⟨hr,h⟩
  · push_neg at h
    left
    funext i
    exact (actualHistoryQZeroCoordinate432 p (actualHistoryUniformRealInside432 p hp hr) i).mp (h i)

theorem actualHistoryAxisLineReal432 (t:ℝ):
    ∀i,((Pi.single (0:Fin 4) (t:ℂ):HistMomentum) i).im=0:=by
  intro i
  by_cases hi:i=0 <;> simp [Pi.single_apply,hi]

theorem actualHistoryAxisLineInside432 (t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):
    (Pi.single (0:Fin 4) (t:ℂ):HistMomentum)∈actualHistoryUniformOpenBox432:=by
  intro i
  change -Real.pi-1/100 < ((Pi.single (0:Fin 4) (t:ℂ):HistMomentum) i).re ∧
    ((Pi.single (0:Fin 4) (t:ℂ):HistMomentum) i).re < Real.pi+1/100 ∧
    -(1/100:ℝ) < ((Pi.single (0:Fin 4) (t:ℂ):HistMomentum) i).im ∧
    ((Pi.single (0:Fin 4) (t:ℂ):HistMomentum) i).im < 1/100
  by_cases hi:i=0
  · subst i
    rw [Pi.single_eq_same]
    simp only [Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨by linarith [ht.1,Real.pi_gt_three],by linarith [ht.2,Real.pi_gt_three],by norm_num,by norm_num⟩
  · rw [Pi.single_eq_of_ne hi]
    simp only [Complex.zero_re,Complex.zero_im]
    exact ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three],by norm_num,by norm_num⟩


/-- Real harmonic equality obtained as a limit of true real
punctured coarse momenta, without evaluating Gmer at zero. -/
theorem actualHistCumulativeRemainderZeroEq432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (hκ:∀s∈steps,0<s.κ)(i:Fin 4):
    (actualDiagonalHistory steps).rem 0 i=actualHistCumulativeRemainderValue432 steps 0 i:=by
  let line:ℝ→HistMomentum:=fun t=>Pi.single (0:Fin 4) (t:ℂ)
  let f:ℝ→ℂ:=fun t=>(actualDiagonalHistory steps).rem (line t) i
  let g:ℝ→ℂ:=fun t=>actualHistCumulativeRemainderValue432 steps (line t) i
  have hc:Continuous line:=by
    apply continuous_pi
    intro i
    by_cases hi:i=0
    · subst i; simpa [line] using Complex.continuous_ofReal
    · simpa [line,Pi.single_apply,hi] using (continuous_const:Continuous (fun _:ℝ=>(0:ℂ)))
  have hf:ContinuousOn f (Set.Icc 0 1):=by
    intro t ht
    exact (((actualDiagonalHistoryUniformPoleAnalytic432 steps hL (line t)
      (actualHistoryUniformOpenInside432 _ (actualHistoryAxisLineInside432 t ht))).rem i).continuousAt.comp
        hc.continuousAt).continuousWithinAt
  have hg:ContinuousOn g (Set.Icc 0 1):=by
    intro t ht
    exact ((actualHistCumulativeRemainderValueAnalyticAt432 steps hL (line t)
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
    exact actualDiagonalHistoryCumulativeRemainder432 steps hL hκ (line t) hP i
  have he' : EqOn f g (Set.Icc 0 1):=
    he.of_subset_closure hf hg Set.Ioc_subset_Icc_self (by
      rw [closure_Ioc (by norm_num : (0:ℝ)≠1)])
  simpa [f,g,line] using he' (show (0:ℝ)∈Set.Icc 0 1 by simp)

theorem actualHistCumulativeRemainderComplexEq432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (hκ:∀s∈steps,0<s.κ)(p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    (actualDiagonalHistory steps).rem p i=actualHistCumulativeRemainderValue432 steps p i:=by
  let f:=fun q:HistMomentum=>(actualDiagonalHistory steps).rem q i
  let g:=fun q:HistMomentum=>actualHistCumulativeRemainderValue432 steps q i
  have hf:AnalyticOnNhd ℂ f actualHistoryUniformOpenBox432:=by
    intro q hq
    exact (actualDiagonalHistoryUniformPoleAnalytic432 steps hL q
      (actualHistoryUniformOpenInside432 q hq)).rem i
  have hg:AnalyticOnNhd ℂ g actualHistoryUniformOpenBox432:=by
    intro q hq
    exact actualHistCumulativeRemainderValueAnalyticAt432 steps hL q
      (actualHistoryUniformOpenInside432 q hq) i
  have hRe:∀q∈actualHistoryUniformOpenBox432,(∀j,(q j).im=0)→f q=g q:=by
    intro q hq hreal
    rcases actualHistoryUniformZeroOrPuncture432 q hq hreal with rfl|hP
    · exact actualHistCumulativeRemainderZeroEq432 steps hL hκ i
    · exact actualDiagonalHistoryCumulativeRemainder432 steps hL hκ q hP i
  exact actualHistoryFourAxisBoxIdentity432 f g _ _ (1/100) (by
    intro i; change -Real.pi-1/100 < Real.pi+1/100; linarith [Real.pi_pos]) (by norm_num) hf hg hRe hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCumulativeRemainderComplexEq432
