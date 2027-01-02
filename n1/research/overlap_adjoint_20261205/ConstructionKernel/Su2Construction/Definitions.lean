import XuGap.FiniteMeasure
import XuGap.ActualU1FiniteWellDefined
import XuGap.ActualU1ResidualStageDec30

/-! The ordered, tested and truncated readings of the original weight. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure


variable {n : ℕ} [NeZero n]

def partialKernel (L : ℕ) (U : Config n) (m : ℝ) : Op n :=
  charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1 + chir *
    (((1/16:ℂ) • wilsonH U) * ∑ j ∈ Finset.range L,
      (signCoeff j : ℂ) • (slack (wilsonH U))^j))))

variable (r : FixedRegulator) (m : ℝ) {k : ℕ}

def partialNumerator (L : ℕ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) : ℂ :=
  ∫ U, (gaugeDensity r.beta U : ℂ) * orderedWord (slotCount r.geometry.n) k
    (orderedMatrix (partialKernel L U m)) (orderRows (f U)) ∂linkMeasure r.geometry.n

variable (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
  (S : Set r.gaugeConfig) (u g : SourceRow r)

def coefficient (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * fieldWord U m q.degree (q.rows U) /
    denominator (n := r.geometry.n) r.beta m

def measured : ℂ := ∫ U in S, c U * coefficient r m q U ∂linkMeasure r.geometry.n

def withEquation : ActualU1FiniteSourceRequest r :=
  ⟨q.degree+2, fun U => extendTest (q.rows U) (u U) (equationRow r.spacing m U (g U))⟩

end XuGap.Su2Construction
end
