import ActualOldUniformPoleAnalyticCore432
import ActualHistoryCumulativePullUniform432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldHistRosterBareNonprincipalPullUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)(hJ:1≤r.J)
    (hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(i:Fin 4)(hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤1/100):
    ‖actualHistCumulativeNonprincipalPull432 (actualHistRosterAsCumulative432 r) hR.1
      actualOldBarePoleSplit432.Gmer p i‖≤
        actualHistAliasPullConstant432 r.J*(72):=by
  classical
  let P:=r.width
  let A:=actualHistUniformFilterConstant432 r.J (1/100)
  let K:ℝ:=72
  let L:=Finset.univ.erase (histPrincipalAlias P hR.1)
  have hPr:0<(P:ℝ):=by exact_mod_cast hR.1
  have hK:0≤K:=by positivity
  unfold actualHistCumulativeNonprincipalPull432
  change ‖(∑l∈L,
    let k:=histAliasMomentum P p l
    actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) k i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-k) i*
      actualOldBarePoleSplit432.Gmer k i)/(P:ℂ)^4‖≤_
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(P:ℝ)^4)).mpr
  calc
    _≤∑l∈L,‖
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (histAliasMomentum P p l) i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histAliasMomentum P p l) i*
      actualOldBarePoleSplit432.Gmer (histAliasMomentum P p l) i‖:=norm_sum_le _ _
    _≤∑l∈L,A^2*K*(P:ℝ)^4*(actualHistAliasWeight432 P r.J l)^2:=by
      apply Finset.sum_le_sum
      intro l hl
      have hne:l≠histPrincipalAlias P hR.1:=(Finset.mem_erase.mp hl).1
      have hG:=actualOldBareGmerAliasBound432 P hOdd p l hne hx hy i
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


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistRosterBareNonprincipalPullUpper432
