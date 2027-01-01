import ActualU01SharpCutoffConnectedQuotient432

/-! Terminal specialization to literal original U01 fieldWord and vacuum.
Only actual physical failed faces are marked. No changed normalization,
independent restarted law, or assertion of a connected norm. -/
noncomputable section
namespace XuGap
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators

def actualU01SharpSourceDensity432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(U:r.gaugeConfig):ℂ:=
  (gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning q.degree (q.rows U)

def actualU01SharpVacuumDensity432 (r:ActualU1FiniteRegulator)
    (U:r.gaugeConfig):ℂ:=
  (gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning

def actualU01SharpComplexFunctional432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ):ℂ:=
  actualOldSharpComplexIntegral432 η (actualU01SharpSourceDensity432 r q) z /
    actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z

theorem actualU01SharpComplexFunctionalReal432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η z:ℝ):
    actualU01SharpComplexFunctional432 r q η (z:ℂ)=
      actualU01SharpCutoffFunctional432 r q η z:=by
  unfold actualU01SharpComplexFunctional432 actualU01SharpCutoffFunctional432
    actualU01SharpCutoffNumerator432 actualU01SharpCutoffVacuum432
    actualOldSharpComplexIntegral432 actualU01SharpSourceDensity432
    actualU01SharpVacuumDensity432
  simp only [actualOldSharpWeightFailedCount432,Complex.ofReal_pow,
    actualOldSharpCount432]

theorem actualU01SharpConnectedPhysicalDerivative432
    (r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r)(η:ℝ)
    (hF:Integrable (actualU01SharpSourceDensity432 r q) (linkMeasure r.geometry.n))
    (hW:Integrable (actualU01SharpVacuumDensity432 r) (linkMeasure r.geometry.n))
    (hPart:∀j:ActualOldSharpCountIndex432 r.geometry.n,
      MeasurableSet {U:r.gaugeConfig|actualOldSharpCount432 η U=j})
    (hFace:∀p:OldPlaquetteIndex r.geometry.n,
      MeasurableSet {U:r.gaugeConfig|p∈actualOldStartupFailed432 η U})
    (z:ℂ)(hZ:actualOldSharpComplexIntegral432 η
      (actualU01SharpVacuumDensity432 r) z≠0):
    HasDerivAt (actualU01SharpComplexFunctional432 r q η)
      (∑p:OldPlaquetteIndex r.geometry.n,
        (actualOldSharpComplexMarkedIntegral432 η
          (actualU01SharpSourceDensity432 r q) z p/
          actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z-
          actualU01SharpComplexFunctional432 r q η z *
            (actualOldSharpComplexMarkedIntegral432 η
              (actualU01SharpVacuumDensity432 r) z p/
              actualOldSharpComplexIntegral432 η
                (actualU01SharpVacuumDensity432 r) z))) z:=by
  exact actualOldSharpConnectedQuotientDeriv432 η
    (actualU01SharpSourceDensity432 r q) (actualU01SharpVacuumDensity432 r)
    hF hW hPart hFace z hZ

end
end XuGap
#print axioms XuGap.actualU01SharpComplexFunctionalReal432
#print axioms XuGap.actualU01SharpConnectedPhysicalDerivative432
