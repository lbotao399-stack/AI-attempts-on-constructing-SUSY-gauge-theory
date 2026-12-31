import BoundaryWords.ReferenceIntegral
import PairedWords.Means

/-! Sharp physical expectations under the original gauge density, controlled by the same positive-mass moment. The vacuum ratio enters once per word. -/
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

theorem envelope_integral (he : Even n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    ‖linkRead β (sharpValue P 0)‖ ≤ seaCost β m P := by
  apply norm_integral_le_of_norm_le (seaCost_int g β m)
  apply Eventually.of_forall
  intro U
  by_cases h : gaugeDensity β U = 0
  · simp [h,seaDensity]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gauge_density_nonnegative β U),
    seaDensity,mul_assoc,sharp_eq,massive]
  simp only [Complex.ofReal_zero,zero_smul,sub_zero,Complex.ofReal_one,one_smul,zero_add]
  exact mul_le_mul_of_nonneg_left (sharp_env he h p b _) (gauge_density_nonnegative β U)

theorem expectation_envelope (he : Even n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (β : ℝ) (e : ∀ U, weighted m (P U) ≤ B) :
    ‖expect β 0 P‖ ≤ (‖denominator (n:=n) β m‖ / ‖denominator (n:=n) β 0‖) * B := by
  change ‖linkRead β (sharpValue P 0) / denominator (n:=n) β 0‖ ≤ _
  rw [norm_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((envelope_integral he g p b β).trans (seaCost_sup he g p b e β)) (norm_nonneg _)

#print axioms BoundaryWords.envelope_integral
#print axioms BoundaryWords.expectation_envelope

end BoundaryWords
end
