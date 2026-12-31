import BoundaryWords.Lighter
import BoundaryWords.ClockCost

/-! Choose a positive reference which is a fixed integer power of the bare spacing. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}

theorem choose_lighter (a : 4 ≤ scale tr N) (p : 0 < m)
    (g : m⁻¹ ≤ scale tr N ^ b) (e : l*2 + (b+1) ≤ k) :
    4 * tr.a N ^ k ≤ (tr.a N ^ l)^2 * m := by
  have h := tr.a_pos N
  have s : tr.a N ≤ 1 := by
    have y : 1 ≤ (tr.a N)⁻¹ := show 1 ≤ scale tr N by linarith
    exact (one_le_inv₀ h).mp y
  have f : tr.a N ^ b ≤ m := by
    rw [scale,inv_pow] at g
    exact (inv_le_inv₀ p (by positivity)).mp g
  have w := mul_le_mul_of_nonneg_right a h.le
  rw [scale,inv_mul_cancel₀ h.ne'] at w
  calc
    _ ≤ 4 * (tr.a N ^ (l*2+(b+1))) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.le s e) (by norm_num)
    _ = (tr.a N ^ l)^2 * (tr.a N ^ b * (4 * tr.a N)) := by
      rw [pow_add,pow_mul,pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by positivity) w).trans f)
        (by positivity)

theorem power_cancel (tr : Trajectory) (l c N : ℕ) :
    tr.a N ^ (l+c) * scale tr N ^ c = tr.a N ^ l := by
  rw [pow_add,scale,mul_assoc,← mul_pow,mul_inv_cancel₀ (tr.a_pos N).ne',one_pow,mul_one]

#print axioms BoundaryWords.choose_lighter
#print axioms BoundaryWords.power_cancel

end BoundaryWords
end
