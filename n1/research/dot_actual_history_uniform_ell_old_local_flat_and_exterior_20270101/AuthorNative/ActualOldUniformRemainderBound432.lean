import ActualOldCumulativePullUniform432
import ActualOldCumulativeRemainderAnalytic432
import ActualHistoryUniformRemainderBound432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
def actualOldHistUniformRemainderConst432 (J:ℕ)(κmin:ℝ):ℝ:=
  72*actualHistAliasPullConstant432 J+2*actualHistNoisePullCap432 J*κmin⁻¹
theorem actualOldDiagonalHistoryUniformRemainderBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    ‖(actualOldDiagonalHistory432 steps).rem p i‖≤actualOldHistUniformRemainderConst432 J κmin:=by
  have hP:=actualHistoryUniformOpenInside432 p hp
  by_cases h0:steps=[]
  · subst steps
    simp [actualOldDiagonalHistory432,actualOldBarePoleSplit432,actualOldHistUniformRemainderConst432]
    have hC:=actualHistAliasPullConstantNonnegative432 J
    unfold actualHistNoisePullCap432
    positivity
  · have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
    have hW:∀s∈steps,3≤s.L:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).2.1
    have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
    rw [actualOldHistCumulativeRemainderComplexEq432 steps hL hκ0 p hp i]
    obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
    have hBase:C.base=actualHistRosterAsCumulative432 r:=
      (actualDiagonalHistoryCovStateBase432 steps).trans hEq
    have hN:=actualHistNoiseValueAbsUpper432 C.noise p i
      (actualHistNoisePullCap432 J*κmin⁻¹) (by unfold actualHistNoisePullCap432; positivity)
      (fun n hn=>actualHistNoiseEndpointUniformUpper432 J steps hA hJ κmin hmin hκ p hP i n hn)
    have hMass:=actualDiagonalHistoryNoiseMassCap432 steps hW
    have hP0:0<C.base.width:=(hBase.symm ▸ hR.1)
    change ‖actualHistCumulativeNonprincipalPull432 C.base hP0 actualOldBarePoleSplit432.Gmer p i+
      actualHistNoiseValue432 C.noise p i‖≤_
    simp only [hBase]
    have hHard:=actualOldHistRosterBareNonprincipalPullUpper432 r hR hOdd
      (by simpa [hRJ] using hJ) hM p i (actualHistoryNumericalCubeWide432 p hP) (fun j=>(hP j).2)
    rw [hRJ] at hHard
    have hNoise:‖actualHistNoiseValue432 C.noise p i‖≤2*actualHistNoisePullCap432 J*κmin⁻¹:=
      hN.trans ((mul_le_mul_of_nonneg_left hMass (by unfold actualHistNoisePullCap432; positivity)).trans_eq
        (by ring))
    calc
      _≤‖actualHistCumulativeNonprincipalPull432 (actualHistRosterAsCumulative432 r) hR.1
          actualOldBarePoleSplit432.Gmer p i‖+
        ‖actualHistNoiseValue432 C.noise p i‖:=
          norm_add_le _ _
      _≤_:=by unfold actualOldHistUniformRemainderConst432; linarith


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformRemainderBound432
