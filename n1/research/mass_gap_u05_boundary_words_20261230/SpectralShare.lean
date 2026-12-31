import BoundaryWords.Fourth
import ThermalWords.Filling

/-! The mass fraction of each singular mode lies between zero and one. Its complement gives the exact sharp-to-positive vacuum product. -/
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
variable {x : ℝ}

def occupied (m x : ℝ) := m^2*(1-x) / massFactor x m

theorem factor_strict (p : 0 < m) (e : x ∈ Set.Icc (0:ℝ) 1) : 0 < massFactor x m := by
  rcases e.1.eq_or_lt with h|h
  · rw [← h,massFactor]
    norm_num
    positivity
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr e.2))

theorem occupied_window (p : 0 < m) (e : x ∈ Set.Icc (0:ℝ) 1) :
    occupied m x ∈ Set.Icc (0:ℝ) 1 := by
  have a := factor_strict p e
  exact ⟨div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr e.2)) a.le,
    (div_le_one a).mpr (le_add_of_nonneg_left e.1)⟩

theorem unfilled (p : 0 < m) (e : x ∈ Set.Icc (0:ℝ) 1) :
    1 - occupied m x = massFactor x 0 / massFactor x m := by
  rw [eq_div_iff (factor_strict p e).ne',occupied,sub_mul,div_mul_cancel₀ _ (factor_strict p e).ne']
  simp [massFactor]

theorem fraction_product (he : Even n) (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    (∏ i, (1 - occupied m (eigenSquare U i))) = (‖vacuum U 0‖ / ‖vacuum U m‖)^4 := by
  rw [div_pow,fourth he h le_rfl zero_le_one,fourth he h p.le b,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => unfilled p (eigen_window h i)

#print axioms BoundaryWords.occupied
#print axioms BoundaryWords.factor_strict
#print axioms BoundaryWords.occupied_window
#print axioms BoundaryWords.unfilled
#print axioms BoundaryWords.fraction_product

end BoundaryWords
end
