import ActualU01SharpNativeSingleFacePressure432

/-! Original local gauge-energy expectation and bare physical
pressure derivative at same fixed regulator. All positive
faces have equal expectation by exact native covariance.
Real log derivative at β0 uses original undivided vacuum
and fixed sharp marker, with volume factor exactly 3V.
Source-only. -/
noncomputable section
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators Matrix Matrix.L2OpNorm

theorem actualU01SharpLocalGaugeEnergyTotal432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    ∑p:OldPlaquetteIndex r.geometry.n,
      (if p.2.1<p.2.2 then actualU01SharpLocalGaugeEnergyFunctional432 r p η (z:ℂ) else 0)=
      (actualU01SharpBareBetaChordExpectation432 r η z:ℂ):=by
  classical
  have hZ:actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) (z:ℂ)=
      (actualU01SharpBareBetaIntegral432 r η z r.beta:ℂ):=by
    rw [actualU01SharpBareBetaIntegralAtBase432,←actualU01SharpRealVacuumIntegralCast432]
  have hterm(p:OldPlaquetteIndex r.geometry.n):
      (if p.2.1<p.2.2 then actualU01SharpLocalGaugeEnergyFunctional432 r p η (z:ℂ) else 0)=
        (∫U:r.gaugeConfig,((if p.2.1<p.2.2 then ‖plaquette U p.1 p.2.1 p.2.2-1‖^2 else 0)*
          actualU01SharpBareBetaDensity432 r η z r.beta U:ℝ) ∂linkMeasure r.geometry.n:ℂ)/
        (actualU01SharpBareBetaIntegral432 r η z r.beta:ℂ):=by
    by_cases hp:p.2.1<p.2.2
    · simp only [hp,if_true,actualU01SharpLocalGaugeEnergyFunctional432,hZ,actualOldSharpComplexIntegral432]
      congr 1
      rw [←integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [] with U
      rw [actualU01SharpLocalGaugeEnergyPhysical432]
      simp [actualU01SharpBareBetaDensity432,actualU01SharpRealVacuumIntegrand432,
        actualOldSharpWeightFailedCount432,actualOldSharpCount432,OriginalMeasure.weight_cast,
        actualU01SharpVacuumDensity432,mul_assoc,mul_comm,mul_left_comm]
    · simp [hp]
  simp_rw [hterm]
  rw [←Finset.sum_div,←Complex.ofReal_sum]
  have hi(p:OldPlaquetteIndex r.geometry.n):
      Integrable (fun U:r.gaugeConfig=>
        (if p.2.1<p.2.2 then ‖plaquette U p.1 p.2.1 p.2.2-1‖^2 else 0)*
          actualU01SharpBareBetaDensity432 r η z r.beta U) (linkMeasure r.geometry.n):=by
    by_cases hp:p.2.1<p.2.2
    · have h0:Integrable (actualU01SharpBareBetaDensity432 r η z r.beta)
          (linkMeasure r.geometry.n):=by
        simpa [actualU01SharpBareBetaDensity432] using actualU01SharpRealVacuumIntegrable432 r η z
      have hc:Continuous (fun U:r.gaugeConfig=>‖plaquette U p.1 p.2.1 p.2.2-1‖^2):=
        ((ActualU1GaugeContinuityU01.plaquette_continuous p.1 p.2.1 p.2.2).sub continuous_const).norm.pow 2
      have hh:=hc.isCompact_range.bddAbove
      obtain ⟨C,hC⟩:=hh
      have hbound:∀U:r.gaugeConfig,‖plaquette U p.1 p.2.1 p.2.2-1‖^2≤max 0 C:=
        fun U=>(hC (Set.mem_range_self U)).trans (le_max_right _ _)
      simpa [hp] using h0.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall
        (fun U=>by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] using hbound U))
    · simp [hp]
  rw [←integral_finsetSum _ (fun p _=>hi p)]
  unfold actualU01SharpBareBetaChordExpectation432
  push_cast
  congr 2
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [Fintype.sum_prod_type,actualU01BarePositiveChordSum432,Finset.sum_mul]

theorem actualU01SharpLocalGaugeEnergyMean432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(p:OldPlaquetteIndex r.geometry.n)
    (hp:p.2.1<p.2.2):
    actualU01SharpBareBetaChordExpectation432 r η z=
      6*(Fintype.card (Site r.geometry.n):ℝ)*
        (actualU01SharpLocalGaugeEnergyFunctional432 r p η (z:ℂ)).re:=by
  have he:=actualU01SharpLocalGaugeEnergyTotal432 r η z
  simp only [Fintype.sum_prod_type] at he
  have hterm(x:Site r.geometry.n)(i j:Fin 4):
      (if i<j then actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η (z:ℂ) else 0)=
        if i<j then actualU01SharpLocalGaugeEnergyFunctional432 r p η (z:ℂ) else 0:=by
    by_cases h:i<j
    · simp only [h,if_true]
      exact actualU01SharpLocalGaugeEnergyAllFaces432 r η (z:ℂ) i j p.2.1 p.2.2 h.ne hp.ne x p.1
    · simp [h]
  simp_rw [hterm] at he
  have hreal:=congrArg Complex.re he
  norm_num [Fin.sum_univ_four] at hreal
  simpa [Complex.mul_re,mul_assoc] using hreal.symm

theorem actualU01SharpLocalGaugeBetaLogRatioDerivative432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η)(p:OldPlaquetteIndex r.geometry.n)
    (hp:p.2.1<p.2.2):
    HasDerivAt (fun b=>Real.log (actualU01SharpBareBetaIntegral432 r η 0 b)-
      Real.log (actualU01SharpBareBetaIntegral432 r η 1 b))
      (-(3*(Fintype.card (Site r.geometry.n):ℝ))*
        ((actualU01SharpLocalGaugeEnergyFunctional432 r p η 0).re-
         (actualU01SharpLocalGaugeEnergyFunctional432 r p η 1).re)) r.beta:=by
  have h:=actualU01SharpBareBetaLogRatioDerivative432 r η hη
  rw [actualU01SharpLocalGaugeEnergyMean432 r η 0 p hp,
    actualU01SharpLocalGaugeEnergyMean432 r η 1 p hp] at h
  convert h using 1 <;> push_cast <;> ring

end XuGap
