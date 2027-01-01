import ActualOldSharpCutoffMarker432
import XuGap.ActualU1FiniteInput

/-! Exact cutoff-interpolated numerator/denominator on the literal
closed original U01 regulator, not the author's doubled projected
law. All ordered physical source rows and the original undivided
vacuum integrand remain unchanged. No new gauge measure. -/
noncomputable section
namespace XuGap
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators

def actualU01SharpCutoffNumerator432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η z:ℝ):ℂ:=
  ∫ U:r.gaugeConfig,(gaugeDensity r.beta U:ℂ) *
    fieldWord U masslessTuning q.degree (q.rows U) *
    (actualOldSharpWeight432 η z U:ℂ) ∂linkMeasure r.geometry.n

def actualU01SharpCutoffVacuum432 (r:ActualU1FiniteRegulator)(η z:ℝ):ℂ:=
  ∫ U:r.gaugeConfig,(gaugeDensity r.beta U:ℂ) *
    vacuum U masslessTuning * (actualOldSharpWeight432 η z U:ℂ)
      ∂linkMeasure r.geometry.n

def actualU01SharpCutoffFunctional432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η z:ℝ):ℂ:=
  actualU01SharpCutoffNumerator432 r q η z/
    actualU01SharpCutoffVacuum432 r η z

theorem actualOldSharpWeightOne432 {n:ℕ}[NeZero n](η:ℝ)(U:Config n):
    actualOldSharpWeight432 η 1 U=1:=by
  simp [actualOldSharpWeight432,actualOldSharpScalar432]

theorem actualU01SharpCutoffNumeratorOne432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η:ℝ):
    actualU01SharpCutoffNumerator432 r q η 1=actualU1SourceNumerator r q:=by
  simp only [actualU01SharpCutoffNumerator432,actualOldSharpWeightOne432,
    Complex.ofReal_one,mul_one,actualU1SourceNumerator,FixedRegulator.originalNumerator,numerator]

theorem actualU01SharpCutoffVacuumOne432 (r:ActualU1FiniteRegulator)(η:ℝ):
    actualU01SharpCutoffVacuum432 r η 1=actualU1VacuumDenominator r:=by
  simp only [actualU01SharpCutoffVacuum432,actualOldSharpWeightOne432,
    Complex.ofReal_one,mul_one,actualU1VacuumDenominator,FixedRegulator.originalDenominator,denominator]

theorem actualU01SharpCutoffFunctionalOne432 (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)(η:ℝ):
    actualU01SharpCutoffFunctional432 r q η 1=actualU1SourceFunctional r q:=by
  unfold actualU01SharpCutoffFunctional432 actualU1SourceFunctional
  rw [actualU01SharpCutoffNumeratorOne432,actualU01SharpCutoffVacuumOne432]

/-- The true original scalar continuation is just the power of the
actual finite physical failed-face count, including at sharp z=0. -/
theorem actualOldSharpWeightFailedCount432 {n:ℕ}[NeZero n]
    (η z:ℝ)(U:Config n):
    actualOldSharpWeight432 η z U=z^(actualOldStartupFailed432 η U).card:=by
  rw [actualOldSharpWeightOnFailed432 η η z le_rfl U]
  calc
    _=∏p∈actualOldStartupFailed432 η U,z:=by
      apply Finset.prod_congr rfl
      intro p hp
      simp [actualOldSharpScalar432,hp]
    _=_:=by rw [Finset.prod_const]

end
end XuGap
#print axioms XuGap.actualU01SharpCutoffFunctionalOne432
#print axioms XuGap.actualOldSharpWeightFailedCount432
