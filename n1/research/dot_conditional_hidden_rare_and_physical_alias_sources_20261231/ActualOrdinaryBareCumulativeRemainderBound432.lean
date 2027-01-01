import ActualOrdinaryBareCumulativeRemainderComplex432
import ActualHistoryUniformRemainderBound432

/-! Ordinary-only actual bare covariance remainder cap.
The true alias normalization is P^-4, actual bare denominator
cost 288 P^2/(1+|l|^2), filter P^2 times squared offset weight,
and one true ordinary noise suffix per chronological step. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualBareBaseGmerAliasBound432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100)(i:Fin 4):
    ‖actualOrdinaryBarePoleSplit432.Gmer (histAliasMomentum P p l) i‖≤
      288*(P:ℝ)^2/(1+actualHistAliasSquare432 P l):=by
  have hn:=actualHistNormalizedAliasDenominator432 1 P (by decide) hP p l hl hx hy
  have he:histScale 1 (histAliasMomentum P p l)=histAliasMomentum P p l:=by
    funext j; simp [histScale]
  rw [he] at hn
  simp only [Nat.cast_one,one_pow,one_mul] at hn
  have hpos:0<(1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2):=by positivity
  rw [actualOrdinaryBareGmer432,one_div,norm_inv]
  have hInv:‖histDelta (histAliasMomentum P p l)‖⁻¹≤
      ((1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2))⁻¹:=
    (inv_le_inv₀ (hpos.trans_le hn) hpos).mpr hn
  simpa [inv_div] using hInv

/-- True nonprincipal cumulative pull of the original bare Wilson
covariance, with its own actual denominator estimate. -/
theorem actualHistRosterBareNonprincipalPullUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)(hJ:1≤r.J)
    (hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(i:Fin 4)(hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤1/100):
    ‖actualHistCumulativeNonprincipalPull432 (actualHistRosterAsCumulative432 r) hR.1
      actualOrdinaryBarePoleSplit432.Gmer p i‖≤
        actualHistAliasPullConstant432 r.J*(288):=by
  classical
  let P:=r.width
  let A:=actualHistUniformFilterConstant432 r.J (1/100)
  let K:=288
  let L:=Finset.univ.erase (histPrincipalAlias P hR.1)
  have hPr:0<(P:ℝ):=by exact_mod_cast hR.1
  have hK:0≤K:=by positivity
  unfold actualHistCumulativeNonprincipalPull432
  change ‖(∑l∈L,
    let k:=histAliasMomentum P p l
    actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) k i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-k) i*
      actualOrdinaryBarePoleSplit432.Gmer k i)/(P:ℂ)^4‖≤_
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(P:ℝ)^4)).mpr
  calc
    _≤∑l∈L,‖
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (histAliasMomentum P p l) i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histAliasMomentum P p l) i*
      actualOrdinaryBarePoleSplit432.Gmer (histAliasMomentum P p l) i‖:=norm_sum_le _ _
    _≤∑l∈L,A^2*K*(P:ℝ)^4*(actualHistAliasWeight432 P r.J l)^2:=by
      apply Finset.sum_le_sum
      intro l hl
      have hne:l≠histPrincipalAlias P hR.1:=(Finset.mem_erase.mp hl).1
      have hG:=actualBareBaseGmerAliasBound432 P hOdd p l hne hx hy i
      have hD:0≤actualHistAliasSquare432 P l:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
      rw [norm_mul]
      calc
        _≤(A^2*(P:ℝ)^2*(actualHistAliasWeight432 P r.J l)^2)*
            (K*(P:ℝ)^2/(1+actualHistAliasSquare432 P l)):=
          mul_le_mul (actualHistRosterAliasProductUpper432 r hR hOdd hM p l i hx hy)
            hG (norm_nonneg _) (by positivity)
        _≤_:=by
          have h:(K*(P:ℝ)^2)/(1+actualHistAliasSquare432 P l)≤K*(P:ℝ)^2:=by
            apply (div_le_iff₀ (by linarith : 0<1+actualHistAliasSquare432 P l)).mpr
            nlinarith [mul_nonneg (mul_nonneg hK (sq_nonneg (P:ℝ))) hD]
          exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    _≤_:=by
      rw [←Finset.mul_sum]
      have hsum:(∑l∈L,(actualHistAliasWeight432 P r.J l)^2)≤actualHistAliasSquareMassConst432:=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
          (fun l _ _=>sq_nonneg _)).trans (actualHistAliasWeightMass432 P r.J hJ)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (by unfold actualHistAliasPullConstant432 A K; ring)


def actualBareUniformRemainderConst432 (J:ℕ)(κmin:ℝ):ℝ:=
  actualHistAliasPullConstant432 J*288+2*actualHistNoisePullCap432 J*κmin⁻¹

theorem actualOrdinaryBareUniformRemainderBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    ‖(actualOrdinaryBareDiagonalHistory432 steps).rem p i‖≤
      actualBareUniformRemainderConst432 J κmin:=by
  have hP:=actualHistoryUniformOpenInside432 p hp
  by_cases h0:steps=[]
  · subst steps
    simp only [actualOrdinaryBareDiagonalHistory432,List.foldl_nil,actualOrdinaryBarePoleSplit432,norm_zero]
    unfold actualBareUniformRemainderConst432 actualHistNoisePullCap432
    have hC:=actualHistAliasPullConstantNonnegative432 J
    positivity
  · have hOdd:∀s∈steps,s.L%2=1:=fun t ht=>(actualHistAdmissionWidths432 J steps hA t ht).1
    have hW:∀s∈steps,3≤s.L:=fun t ht=>(actualHistAdmissionWidths432 J steps hA t ht).2.1
    rw [actualBareCumulativeRemainderComplexEq432 steps hOdd
      (fun t ht=>hmin.trans_le (hκ t ht)) p hp i]
    obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
    have hBase:C.base=actualHistRosterAsCumulative432 r:=
      (actualDiagonalHistoryCovStateBase432 steps).trans hEq
    have hN:=actualHistNoiseValueAbsUpper432 C.noise p i
      (actualHistNoisePullCap432 J*κmin⁻¹) (by unfold actualHistNoisePullCap432; positivity)
      (fun n hn=>actualHistNoiseEndpointUniformUpper432 J steps hA hJ κmin hmin hκ p hP i n hn)
    have hMass:=actualDiagonalHistoryNoiseMassCap432 steps hW
    have hP0:0<C.base.width:=(hBase.symm ▸ hR.1)
    change ‖actualHistCumulativeNonprincipalPull432 C.base hP0 actualOrdinaryBarePoleSplit432.Gmer p i+
      actualHistNoiseValue432 C.noise p i‖≤_
    rw [hBase]
    have hBare:=actualHistRosterBareNonprincipalPullUpper432 r hR hOdd
      (by simpa [hRJ] using hJ) hM p i (actualHistoryNumericalCubeWide432 p hP) (fun j=>(hP j).2)
    rw [hRJ] at hBare
    have hNoise:‖actualHistNoiseValue432 C.noise p i‖≤2*actualHistNoisePullCap432 J*κmin⁻¹:=
      hN.trans ((mul_le_mul_of_nonneg_left hMass (by unfold actualHistNoisePullCap432; positivity)).trans_eq
        (by ring))
    exact (norm_add_le _ _).trans (add_le_add hBare hNoise)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistRosterBareNonprincipalPullUpper432
