import BoundaryWords.RelativeRows

/-! The positive frame controls every mass in the entire closed segment from zero to the reference mass. -/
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

theorem mass_segment (p : 0 < m) (U : Config n) (t : ℝ) :
    massive U t = ((1-t/m:ℝ):ℂ) • overlap U + ((t/m:ℝ):ℂ) • massive U m := by
  rw [mass_split U t,mass_split U m,smul_add,smul_smul,
    ← Complex.ofReal_mul,div_mul_cancel₀ t p.ne']
  push_cast
  module

theorem segment_bound (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ t) (e : t ≤ m) : ‖transformed U m (massive U t)‖ ≤ 1 := by
  have g : conjugated U m (massive U t) =
      ((1-t/m:ℝ):ℂ) • conjugated U m (overlap U) + ((t/m:ℝ):ℂ) • charge := by
    rw [← charged h p b]
    unfold conjugated majoranaMatrix
    rw [mass_segment p U t]
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  have f := div_nonneg a p.le
  have j := sub_nonneg.mpr ((div_le_one p).mpr e)
  apply (skew_bound (orderedMatrix (conjugated U m (massive U t)))).trans
  apply (reorder_bound (conjugated U m (massive U t)) (slotOrder n).symm).trans
  rw [g]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg f,abs_of_nonneg j,charge_norm,mul_one]
  exact (add_le_add (mul_le_of_le_one_right j (sharp_radius h p b)) le_rfl).trans_eq
    (sub_add_cancel 1 (t/m))

theorem mass_step (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) (t s : ℝ) :
    ‖transformed U m (massive U t) - transformed U m (massive U s)‖ ≤ |t-s| / m := by
  apply (transformed_gap h p b _ _).trans
  apply div_le_div_of_nonneg_right _ p.le
  rw [mass_split U t,mass_split U s,add_sub_add_left_eq_sub,← sub_smul,
    ← Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (overlap_complement_norm β U h)

#print axioms BoundaryWords.mass_segment
#print axioms BoundaryWords.segment_bound
#print axioms BoundaryWords.mass_step

end BoundaryWords
end
