import BoundaryWords.SegmentPolynomial
import BoundaryWords.ReferenceExpectation
import BoundaryWords.ReferenceScale

/-! Comparison under the original gauge density with an unchanged auxiliary mass for every target. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

theorem segment_integral (he : Even n) (q : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ t) (e : t ≤ m) (β : ℝ) :
    ‖linkRead β (sharpValue P t)‖ ≤ seaCost β m P := by
  apply norm_integral_le_of_norm_le (seaCost_int q β m)
  apply Eventually.of_forall
  intro U
  by_cases h : gaugeDensity β U = 0
  · simp [h,seaDensity]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gauge_density_nonnegative β U),
    seaDensity,mul_assoc,sharp_eq]
  exact mul_le_mul_of_nonneg_left (segment_env he h p b a e _) (gauge_density_nonnegative β U)

theorem segment_integral_lip (he : Even n) (q : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ t) (e : t ≤ m) (f : 0 ≤ s) (g : s ≤ m) (β : ℝ) :
    ‖linkRead β (sharpValue P t) - linkRead β (sharpValue P s)‖ ≤
      seaCost β m P * stepCost n m t s := by
  rw [linkRead,linkRead,seaCost,← integral_sub
    (show SummableLinks β (sharpValue P t) from LatticeDag.Compact.good_integrable β t q)
    (show SummableLinks β (sharpValue P s) from LatticeDag.Compact.good_integrable β s q),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((seaCost_int q β m).mul_const _)
  apply Eventually.of_forall
  intro U
  dsimp only
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β U),seaDensity,mul_assoc,mul_assoc,
    ← mul_assoc ‖vacuum U m‖,sharp_eq,sharp_eq]
  exact mul_le_mul_of_nonneg_left (segment_lip he h p b a e f g _)
    (gauge_density_nonnegative β U)

#print axioms BoundaryWords.segment_integral
#print axioms BoundaryWords.segment_integral_lip

end BoundaryWords
end
