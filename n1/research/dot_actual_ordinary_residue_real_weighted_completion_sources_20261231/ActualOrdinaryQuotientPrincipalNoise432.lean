import ActualOrdinaryQuotientHighNoise432

/-! Principal fine alias is paid by the actual one soft noise
row and the actual high-field noise already estimated, after
the exact gauge choice χ'=0. Includes harmonic p=0. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOrdinaryPrincipalFilterConst432 (J:ℕ):ℝ:=
  actualHistPrincipalLineLowerConst432^(4*J+1)

theorem actualOrdinaryPrincipalFilterConstPositive432 (J:ℕ):
    0<actualOrdinaryPrincipalFilterConst432 J:=by
  unfold actualOrdinaryPrincipalFilterConst432 actualHistPrincipalLineLowerConst432
  positivity

theorem actualOrdinaryQuotientPrincipalFilterLower432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hr:∀j,(p j).im=0)(hx:∀j,|(p j).re|≤3*Real.pi/2):
    (step.L:ℝ)*actualOrdinaryPrincipalFilterConst432 step.J≤
      ‖histFilter step.L step.J (histAliasMomentum step.L p (histPrincipalAlias step.L step.hL)) i‖:=by
  rw [actualOrdinaryPrincipalAliasMomentum432]
  have hB:=actualHistPrincipalCommonBoxLower432 step.L step.hL p hr hx
  have hL:=actualHistPrincipalLineRealLower432 step.L step.hL p i (hr i) (hx i)
  have hLp:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hC:0≤actualHistPrincipalLineLowerConst432:=by unfold actualHistPrincipalLineLowerConst432; positivity
  have hLine:(step.L:ℝ)*actualHistPrincipalLineLowerConst432≤‖histLine step.L (histScale step.L p) i‖:=by
    exact (by simpa [mul_comm] using (le_div_iff₀ hLp).mp hL)
  have hBox:=pow_le_pow_left₀ (pow_nonneg hC _) hB step.J
  unfold histFilter actualOrdinaryPrincipalFilterConst432
  rw [norm_mul,norm_pow]
  calc
    _=(actualHistPrincipalLineLowerConst432^4)^step.J*
        ((step.L:ℝ)*actualHistPrincipalLineLowerConst432):=by rw [←pow_mul,pow_succ]; ring
    _≤_:=mul_le_mul hBox hLine (by positivity) (pow_nonneg (norm_nonneg _) _)

theorem actualOrdinaryQuotientPrincipalNoisePrice432
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJ:1≤step.J)
    (p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(i:Fin 4)
    (hr:∀j,(p j).im=0)(hx:∀j,|(p j).re|≤3*Real.pi/2):
    let v:=actualOrdinaryQuotientFine432 step p a χ
    let l0:=histPrincipalAlias step.L step.hL
    (step.L:ℝ)^2*(actualOrdinaryPrincipalFilterConst432 step.J)^2*‖v l0 i‖^2≤
      2*‖actualOrdinaryAliasNoiseMode432 step p a χ i‖^2+
      2*((step.L:ℝ)^4*actualOrdinaryQuotientFilterMassConst432 step.J*
        (∑l∈Finset.univ.erase l0,(histDelta (histAliasMomentum step.L p l)).re*‖v l i‖^2)):=by
  dsimp only
  let l0:=histPrincipalAlias step.L step.hL
  let v:=actualOrdinaryQuotientFine432 step p a χ
  let N:=actualOrdinaryAliasNoiseMode432 step p a χ i
  let F:=fun l=>histFilter step.L step.J (histAliasMomentum step.L p l) i
  let H:=∑l∈Finset.univ.erase l0,F l*v l i
  have hNoise:=actualOrdinaryQuotientNoiseInvariant432 step p a χ i
  rw [actualOrdinaryQuotientCoarseZero432 step p a χ hr hx] at hNoise
  unfold actualOrdinaryAliasNoiseMode432 at hNoise
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ l0)] at hNoise
  have hN:F l0*v l0 i+H=N:=by simpa [F,H,N,v,l0, mul_zero,sub_zero] using hNoise
  have hLow:=actualOrdinaryQuotientPrincipalFilterLower432 step p i hr hx
  have hprod:(step.L:ℝ)*actualOrdinaryPrincipalFilterConst432 step.J*‖v l0 i‖≤
      ‖F l0*v l0 i‖:=by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hLow (norm_nonneg _)
  have hTri:‖F l0*v l0 i‖≤‖N‖+‖H‖:=by
    rw [show F l0*v l0 i=N-H by linear_combination hN]
    exact norm_sub_le _ _
  have h0:0≤(step.L:ℝ)*actualOrdinaryPrincipalFilterConst432 step.J*‖v l0 i‖:=
    mul_nonneg (mul_nonneg (by positivity) (actualOrdinaryPrincipalFilterConstPositive432 step.J).le)
      (norm_nonneg _)
  have hSq:=pow_le_pow_left₀ h0 (hprod.trans hTri) 2
  have hCS:=actualOrdinaryQuotientHighNoise432 step hOdd hJ p v i hr hx
  change ‖H‖^2≤_ at hCS
  calc
    _=((step.L:ℝ)*actualOrdinaryPrincipalFilterConst432 step.J*‖v l0 i‖)^2:=by ring
    _≤(‖N‖+‖H‖)^2:=hSq
    _≤2*‖N‖^2+2*‖H‖^2:=by nlinarith [sq_nonneg (‖N‖-‖H‖)]
    _≤_:=by linarith [hCS]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientPrincipalNoisePrice432
