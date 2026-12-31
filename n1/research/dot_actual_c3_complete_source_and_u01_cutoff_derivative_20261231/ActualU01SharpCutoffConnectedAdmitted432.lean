import ActualU01SharpCutoffVacuumPositive432

/-! Actual original U01 admitted physical row representatives:
all finite scalar interpolation hypotheses except the genuine source
regularity receipt eliminated using original U01/U02 theorems.
No analytic or connected bound uniform in scale. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01

theorem actualU01SharpConnectedDerivativeAdmitted432
    (r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r)(η z:ℝ)
    (hη:0<η)(hz:0≤z)
    (h:∀j:Fin q.degree,∃f:r.gaugeConfig→r.slots→ℂ,Continuous f ∧
      ∀U:r.gaugeConfig,gaugeDensity r.beta U≠0→q.rows U j=f U):
    HasDerivAt (actualU01SharpComplexFunctional432 r q η)
      (∑p:OldPlaquetteIndex r.geometry.n,
        (actualOldSharpComplexMarkedIntegral432 η
          (actualU01SharpSourceDensity432 r q) (z:ℂ) p/
          actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) (z:ℂ)-
          actualU01SharpComplexFunctional432 r q η (z:ℂ) *
            (actualOldSharpComplexMarkedIntegral432 η
              (actualU01SharpVacuumDensity432 r) (z:ℂ) p/
              actualOldSharpComplexIntegral432 η
                (actualU01SharpVacuumDensity432 r) (z:ℂ)))) (z:ℂ):=
  actualU01SharpConnectedPhysicalDerivativeBorel432 r q η
    (actualU01SharpSourceIntegrable432 r q h)
    (actualU01SharpVacuumIntegrable432 r) (z:ℂ)
    (actualU01SharpComplexVacuumNonzero432 r η z hη hz)

end
end XuGap
#print axioms XuGap.actualU01SharpConnectedDerivativeAdmitted432
