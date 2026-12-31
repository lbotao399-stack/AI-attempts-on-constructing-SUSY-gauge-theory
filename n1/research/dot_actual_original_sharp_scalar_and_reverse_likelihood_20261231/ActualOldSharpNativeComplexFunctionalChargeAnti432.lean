import ActualOldSharpNativeFieldWordChargeAnti432

/-! Literal original finite normalized sharp physical source
under actual native charge anti-linear generator. At real
marker same original vacuum normalization; complex marker
conjugated. Gauge-density-zero configurations vanish before
using admitted matrix reality. Source-only. -/
namespace XuGap
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualU2VacuumSign
open scoped Matrix BigOperators

def actualOldChargeAntiRequest432(r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r):
    ActualU1FiniteSourceRequest r where
  degree:=q.degree
  rows:=fun U=>actualOldChargeAntiSourceRow432 (q.rows U)

theorem actualOldSharpComplexPhysicalNumeratorChargeAnti432(r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ):
    star (actualOldSharpComplexPhysicalNumerator432 r q η z)=
      actualOldSharpComplexPhysicalNumerator432 r (actualOldChargeAntiRequest432 r q) η (star z):=by
  unfold actualOldSharpComplexPhysicalNumerator432 actualOldSharpComplexIntegral432
  rw [Complex.star_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [←Complex.star_def,star_mul,star_pow,actualOldGaugeWeightedWordChargeAnti432]
  rfl

theorem actualOldSharpComplexPhysicalVacuumChargeAnti432(r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ):
    star (actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z)=
      actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) (star z):=by
  unfold actualOldSharpComplexIntegral432
  rw [Complex.star_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [←Complex.star_def,star_mul,star_pow]
  congr 1
  unfold actualU01SharpVacuumDensity432
  by_cases h:gaugeDensity r.beta U=0
  · simp [h]
  · rw [star_mul,Complex.conj_ofReal,vacuum_real r.beta U h]

theorem actualOldSharpComplexPhysicalFunctionalChargeAnti432(r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ):
    star (actualOldSharpComplexPhysicalFunctional432 r q η z)=
      actualOldSharpComplexPhysicalFunctional432 r (actualOldChargeAntiRequest432 r q) η (star z):=by
  unfold actualOldSharpComplexPhysicalFunctional432
  rw [star_div₀,actualOldSharpComplexPhysicalNumeratorChargeAnti432,
    actualOldSharpComplexPhysicalVacuumChargeAnti432]

theorem actualOldSharpPhysicalFunctionalChargeAntiReal432(r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η z:ℝ):
    star (actualU01SharpCutoffFunctional432 r q η z)=
      actualU01SharpCutoffFunctional432 r (actualOldChargeAntiRequest432 r q) η z:=by
  rw [←actualOldSharpPhysicalFunctionalLiteral432,←actualOldSharpPhysicalFunctionalLiteral432,
    actualOldSharpComplexPhysicalFunctionalChargeAnti432,Complex.conj_ofReal]

end
end XuGap
