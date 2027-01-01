import ActualHistoryCumulativeFilterUniform432
import ActualHistoryHardBaseGmerBound432

/-! Actual cumulative suffix numerical pull estimate, using
the true physical alias sum and exact normalizations. Its
two concrete clients are original hard2 and ordinary noise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistRosterAsCumulative432 (r:ActualHistBoxRoster432):ActualHistCumulative432:=
  ⟨r.width,r.value⟩

def actualHistAliasSquareMassConst432:ℝ:=
  (∑' z:ℤ,actualHistIntegerWeight432 z)^4

theorem actualHistAliasSquareMassConstNonnegative432:0≤actualHistAliasSquareMassConst432:=by
  unfold actualHistAliasSquareMassConst432
  positivity

def actualHistAliasPullConstant432 (J:ℕ):ℝ:=
  (actualHistUniformFilterConstant432 J (1/100))^2*actualHistAliasSquareMassConst432

theorem actualHistAliasPullConstantNonnegative432 (J:ℕ):0≤actualHistAliasPullConstant432 J:=
  mul_nonneg (sq_nonneg _) actualHistAliasSquareMassConstNonnegative432

theorem actualHistRosterAliasProductUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(l:HistAlias r.width)(i:Fin 4)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤1/100):
    let k:=histAliasMomentum r.width p l
    ‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) k i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-k) i‖≤
      ((actualHistUniformFilterConstant432 r.J (1/100))^2)*(r.width:ℝ)^2*
        (actualHistAliasWeight432 r.width r.J l)^2:=by
  dsimp only [actualHistCumulativeFilter432,actualHistRosterAsCumulative432]
  rw [norm_mul]
  have h1:=actualHistRosterFilterAliasUpper432 r hR hOdd hM p l i (1/100) (by norm_num) hx hy
  have h2:=actualHistRosterFilterAliasReverseUpper432 r hR hOdd hM p l i (1/100) (by norm_num) hx hy
  calc
    _≤_:=mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (actualHistUniformFilterConstantNonnegative432 _ _) (by positivity))
        (actualHistAliasWeightNonnegative432 _ _ _))
    _=_:=by ring

/-- True nonprincipal cumulative pull of the original hard2
covariance, with its own actual denominator estimate. -/
theorem actualHistRosterHardNonprincipalPullUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)(hJ:1≤r.J)
    (hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(i:Fin 4)(hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤1/100):
    ‖actualHistCumulativeNonprincipalPull432 (actualHistRosterAsCumulative432 r) hR.1
      actualHardTwoPoleSplit.Gmer p i‖≤
        actualHistAliasPullConstant432 r.J*(104*Real.exp (1/50)):=by
  classical
  let P:=r.width
  let A:=actualHistUniformFilterConstant432 r.J (1/100)
  let K:=104*Real.exp (1/50)
  let L:=Finset.univ.erase (histPrincipalAlias P hR.1)
  have hPr:0<(P:ℝ):=by exact_mod_cast hR.1
  have hK:0≤K:=by positivity
  unfold actualHistCumulativeNonprincipalPull432
  change ‖(∑l∈L,
    let k:=histAliasMomentum P p l
    actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) k i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-k) i*
      actualHardTwoPoleSplit.Gmer k i)/(P:ℂ)^4‖≤_
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(P:ℝ)^4)).mpr
  calc
    _≤∑l∈L,‖
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (histAliasMomentum P p l) i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histAliasMomentum P p l) i*
      actualHardTwoPoleSplit.Gmer (histAliasMomentum P p l) i‖:=norm_sum_le _ _
    _≤∑l∈L,A^2*K*(P:ℝ)^4*(actualHistAliasWeight432 P r.J l)^2:=by
      apply Finset.sum_le_sum
      intro l hl
      have hne:l≠histPrincipalAlias P hR.1:=(Finset.mem_erase.mp hl).1
      have hG:=actualHardBaseGmerAliasBound432 P hOdd p l hne hx hy i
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

/-- A true ordinary noise suffix has P^-2 total price. -/
theorem actualHistRosterNoisePullUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)(hJ:1≤r.J)
    (hM:actualHistBoxRosterRatioMass432 r≤1)
    (κ:ℝ)(hκ:0<κ)
    (p:HistMomentum)(i:Fin 4)(hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤1/100):
    ‖actualHistCumulativePull432 (actualHistRosterAsCumulative432 r)
      (fun _ _=>(κ:ℂ)⁻¹) p i‖≤
        actualHistAliasPullConstant432 r.J*κ⁻¹/(r.width:ℝ)^2:=by
  let P:=r.width
  let A:=actualHistUniformFilterConstant432 r.J (1/100)
  have hPr:0<(P:ℝ):=by exact_mod_cast hR.1
  unfold actualHistCumulativePull432
  change ‖(∑l:HistAlias P,
    let k:=histAliasMomentum P p l
    actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) k i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-k) i*
      (κ:ℂ)⁻¹)/(P:ℂ)^4‖≤_
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(P:ℝ)^4)).mpr
  calc
    _≤∑l:HistAlias P,‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r)
        (histAliasMomentum P p l) i*
      actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histAliasMomentum P p l) i*
      (κ:ℂ)⁻¹‖:=norm_sum_le _ _
    _≤∑l:HistAlias P,A^2*(P:ℝ)^2*κ⁻¹*(actualHistAliasWeight432 P r.J l)^2:=by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ]
      exact (mul_le_mul_of_nonneg_right
        (actualHistRosterAliasProductUpper432 r hR hOdd hM p l i hx hy) (by positivity)).trans_eq (by ring)
    _≤_:=by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 P r.J hJ)
        (by positivity)).trans_eq (by unfold actualHistAliasPullConstant432 A actualHistAliasSquareMassConst432; dsimp [P] at hPr ⊢; field_simp [hPr.ne'] <;> ring)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistRosterHardNonprincipalPullUpper432
#print axioms Step17Source.Occupied.HardTwo.actualHistRosterNoisePullUpper432
