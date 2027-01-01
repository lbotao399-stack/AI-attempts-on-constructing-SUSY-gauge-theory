import ActualU01SharpBareBetaIntegral432

/-! Actual local gauge-energy insertion on the SAME original
U01/U02 undivided vacuum scalar law, not a new fermion-word
or cloned source. Its exact external sharp-marker derivative
is the true sum of connected marked physical faces, including
the z=0 endpoint. Source-only; no uniform rooted bound. -/
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section

def actualU01SharpLocalGaugeEnergyDensity432
    (r:ActualU1FiniteRegulator)(p:OldPlaquetteIndex r.geometry.n)(U:r.gaugeConfig):ℂ:=
  ((OriginalMeasure.weight r U*
    actualChordSquared (plaquette U p.1 p.2.1 p.2.2)):ℝ)

theorem actualU01SharpLocalGaugeEnergyPhysical432
    (r:ActualU1FiniteRegulator)(p:OldPlaquetteIndex r.geometry.n)(U:r.gaugeConfig):
    actualU01SharpLocalGaugeEnergyDensity432 r p U=
      actualU01SharpVacuumDensity432 r U*
      (‖plaquette U p.1 p.2.1 p.2.2-1‖^2:ℝ):=by
  have he:=actualOldFundChordSquared432 (actualOldPlaquetteGroup432 U p)
  rw [actualOldPlaquetteGroupRead432] at he
  unfold actualU01SharpLocalGaugeEnergyDensity432
  rw [←he,Complex.ofReal_mul,OriginalMeasure.weight_cast]
  rfl

theorem actualU01SharpLocalGaugeEnergyDensityIntegrable432
    (r:ActualU1FiniteRegulator)(p:OldPlaquetteIndex r.geometry.n):
    Integrable (actualU01SharpLocalGaugeEnergyDensity432 r p) (linkMeasure r.geometry.n):=by
  have hc:Continuous (fun U:r.gaugeConfig=>actualChordSquared (plaquette U p.1 p.2.1 p.2.2)):=by
    unfold actualChordSquared
    exact continuous_const.sub
      (ActualU1GaugeContinuityU01.traceReal_continuous.comp
        (ActualU1GaugeContinuityU01.plaquette_continuous p.1 p.2.1 p.2.2))
  have hF:Continuous (actualU01SharpLocalGaugeEnergyDensity432 r p):=
    Complex.continuous_ofReal.comp ((OriginalMeasure.weight_continuous r).mul hc)
  letI:=OriginalMeasure.links_probability r.geometry.n
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def actualU01SharpLocalGaugeEnergyFunctional432
    (r:ActualU1FiniteRegulator)(p:OldPlaquetteIndex r.geometry.n)(η:ℝ)(z:ℂ):ℂ:=
  actualOldSharpComplexIntegral432 η (actualU01SharpLocalGaugeEnergyDensity432 r p) z/
    actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z

theorem actualU01SharpLocalGaugeEnergyMarkerDerivative432
    (r:ActualU1FiniteRegulator)(p:OldPlaquetteIndex r.geometry.n)(η z:ℝ)(hη:0<η)(hz:0≤z):
    HasDerivAt (actualU01SharpLocalGaugeEnergyFunctional432 r p η)
      (∑q:OldPlaquetteIndex r.geometry.n,
        (actualOldSharpComplexMarkedIntegral432 η (actualU01SharpLocalGaugeEnergyDensity432 r p)
          (z:ℂ) q/actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) (z:ℂ)-
         actualU01SharpLocalGaugeEnergyFunctional432 r p η (z:ℂ)*
          (actualOldSharpComplexMarkedIntegral432 η (actualU01SharpVacuumDensity432 r) (z:ℂ) q/
            actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) (z:ℂ)))) (z:ℂ):=
  actualOldSharpConnectedQuotientDeriv432 η _ _
    (actualU01SharpLocalGaugeEnergyDensityIntegrable432 r p)
    (actualU01SharpVacuumIntegrable432 r)
    (actualOldSharpPhysicalCountPartBorel432 η)
    (actualOldSharpPhysicalFailedFaceBorel432 η) (z:ℂ)
    (actualU01SharpComplexVacuumNonzero432 r η z hη hz)

end
end XuGap
