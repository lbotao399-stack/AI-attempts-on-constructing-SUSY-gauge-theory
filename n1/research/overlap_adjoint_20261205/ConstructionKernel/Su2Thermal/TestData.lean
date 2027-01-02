import Su2Thermal.Rotations

open Thermal

namespace Thermal.Su2Construction
export XuGap.Su2Construction (degreeCut contactCost gamma_three windWeight)
namespace Torus
export XuGap.Su2Construction.Torus (cls cls_value cls_add cls_neg cls_one cls_period cls_zero
  turn_add turn_mirror turn_period turn_zero val_negative wraps_add wraps_negate
  add_cls axisSeam axisSeam_add turnSign turnSign_sq turnSign_star wraps wraps_unique
  adj_inv last_iff neg_val_zero)
end Torus
end Thermal.Su2Construction

set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Definitions.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure
variable {n : Shape}
variable (r : FixedRegulator) (m : ℝ) {k : ℕ}
variable (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
  (S : Set r.gaugeConfig) (u g : SourceRow r)

def coefficient (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * fieldWord U m q.degree (q.rows U) /
    denominator (n := r.geometry.n) r.beta m

def measured : ℂ := ∫ U in S, c U * coefficient r m q U ∂linkMeasure r.geometry.n

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

abbrev SourcePolynomial (r : FixedRegulator) := r.gaugeConfig → Bra r.slots

variable (r : FixedRegulator)

def sameSource (P Q : SourcePolynomial r) : Prop :=
  ∀ U, gaugeDensity r.beta U ≠ 0 → P U = Q U

def insertion {k : ℕ} (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) : SourcePolynomial r :=
  fun U => c U • blade (f U)

inductive Presentation (μ : ℝ) : SourcePolynomial r → ℝ → Prop where
  | zero : Presentation μ 0 0
  | word {k : ℕ} (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
      (C : ℝ) (L : Fin k → ℝ) (hc : Measurable c) (hf : Measurable f)
      (hC : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
      (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
      (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i) :
      Presentation μ (insertion r c f) (C * ∏ i, (Real.sqrt μ⁻¹ * L i))
  | add {P Q : SourcePolynomial r} {s t : ℝ} :
      Presentation μ P s → Presentation μ Q t → Presentation μ (P + Q) (s + t)
  | agree {P Q : SourcePolynomial r} {s : ℝ} :
      sameSource r P Q → Presentation μ P s → Presentation μ Q s

def finiteTest (μ : ℝ) (P : SourcePolynomial r) : Prop := ∃ s, Presentation r μ P s

def testNorm (μ : ℝ) (P : SourcePolynomial r) : ℝ := sInf {s | Presentation r μ P s}

def testDensity (m : ℝ) (P : SourcePolynomial r) (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * fieldKet U m (P U)

def testIntegral (m : ℝ) (P : SourcePolynomial r) (S : Set r.gaugeConfig) : ℂ :=
  ∫ U in S, testDensity r m P U / denominator (n := r.geometry.n) r.beta m
    ∂linkMeasure r.geometry.n

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Range.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure
open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01
variable {n : Shape}

def partialOverlap (L : ℕ) (U : Config n) : Op n :=
  (1/2:ℂ) • (1 + chir * (((1/16:ℂ) • wilsonH U) * ∑ j ∈ Finset.range L,
    (signCoeff j : ℂ) • (slack (wilsonH U))^j))

end Thermal.Su2Construction
end
end
