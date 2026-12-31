import BoundaryWords.ProductChord

/-! Only the square-root scale is needed for a uniform chord bound on each vacuum. This includes configurations with vanishing sharp weight. -/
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

theorem vacuum_increasing (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 ≤ m) (e : m ≤ t) (b : t ≤ 1) :
    ‖vacuum U m‖ ≤ ‖vacuum U t‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (norm_nonneg _)
  rw [fourth he h p (e.trans b),fourth he h (p.trans e) b]
  exact Finset.prod_le_prod (fun i _ => factor_pos (eigen_window h i) _)
    (fun i _ => increasing_mass (eigen_window h i) p e)

theorem vacuum_chord (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 ≤ m) (b : m ≤ 1) (hr : 0 ≤ r) (q : r ≤ 1) :
    ‖vacuum U (r^2*m)‖ - ‖vacuum U 0‖ ≤ r * (‖vacuum U m‖ - ‖vacuum U 0‖) := by
  have e : 0 ≤ r^2*m := by positivity
  have f : r^2*m ≤ m := mul_le_of_le_one_left p (pow_le_one₀ hr q)
  have v := vacuum_increasing he h le_rfl p b
  have a := fourth_chord (norm_nonneg _) v hr q
  rw [sub_le_iff_le_add',add_comm]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (add_nonneg (mul_nonneg hr (sub_nonneg.mpr v))
    (norm_nonneg _))
  rw [add_comm]
  refine (sub_le_sub_iff_right _).mp (le_trans ?_ a)
  rw [fourth he h e (f.trans b),fourth he h p b,fourth he h le_rfl (by norm_num)]
  exact chord_product (by positivity) (fun i => factor_pos (eigen_window h i) _)
    (fun i => increasing_mass (eigen_window h i) le_rfl e)
    (fun i => increasing_mass (eigen_window h i) e f)
    (fun i => by unfold massFactor; exact le_of_eq (by ring)) _

#print axioms BoundaryWords.vacuum_increasing
#print axioms BoundaryWords.vacuum_chord

end BoundaryWords
end
