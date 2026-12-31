import LinkVolume.UnitSea
import SeaDisk.Rescale

/-! An absolute envelope for each ordinary moment, with its factorial normalization. No positivity of a single word is assumed. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}

theorem unit_generating (h : Even n) (β : ℝ) :
    ‖(generating n β).eval 1‖ ≤
      2^pairCount n * (gaugeMass n β / ‖denominator (n:=n) β 0‖) := by
  rw [combine_ratio n β (by norm_num : (1:ℂ)+1 ≠ 0),norm_mul,norm_pow,norm_div,
    show ‖(1:ℂ)+1‖ = (2:ℝ) by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact inside_disk h β (by norm_num)

theorem moment_cap (h : Even n) (β : ℝ) (q : j ≤ pairCount n) :
    ‖amplitude n β j‖ ≤ (j.factorial:ℝ) * (2^pairCount n *
      (gaugeMass n β / ‖denominator (n:=n) β 0‖)) := by
  have w := (generating_bright h β).single (generating_degree n β) zero_le_one q
  rw [generating_coeff β q,norm_div,Complex.norm_natCast,one_pow,mul_one,
    Complex.ofReal_one] at w
  have e := w.trans (unit_generating h β)
  rw [mul_comm]
  exact (div_le_iff₀ (show 0 < (j.factorial:ℝ) by exact_mod_cast Nat.factorial_pos j)).mp e

#print axioms LinkVolume.unit_generating
#print axioms LinkVolume.moment_cap

end LinkVolume
end
