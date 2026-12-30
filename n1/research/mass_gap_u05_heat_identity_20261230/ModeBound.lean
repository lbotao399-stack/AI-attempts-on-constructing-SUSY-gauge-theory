import ThermalWords.Cells

/-! The Wilson cosine modes are contractions on the admitted set. Each full spin-colour trace at one site has magnitude at most twelve. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01
variable {d k l : ℕ} {x : Site n} {V : Config n} {β' : ℝ}

theorem mode_bound {t : ℝ} (h : t^2 ≤ 1) (k : ℕ) : |mode t k| ≤ 1 := by
  obtain ⟨z,hz,hx⟩ := unit_lift t h
  rw [← hx,← circle_power hz]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow,hz,one_pow])

theorem harmonic_bound (s : gaugeDensity β U ≠ 0) (k : ℕ) :
    ‖harmonic (wilsonH U) k‖ ≤ 1 := by
  rw [harmonic_spec (actual_wilson_hermitian U)]
  exact spec_bound _ zero_le_one fun i =>
    mode_bound (on_segment (admitted_gap s i) (upper_squared s i)) _

omit [NeZero n] in
theorem slot_bound (A : Op n) (i j : Slot n) : ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec v)
  simpa [Matrix.mulVec,dotProduct,v,EuclideanSpace.single_apply,mul_ite] using h

theorem modeCell_bound (s : gaugeDensity β U ≠ 0) (k : ℕ) (x : Site n) :
    |modeCell k x U| ≤ 12 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 4 × Fin 3, (1:ℝ) := Finset.sum_le_sum fun _ _ =>
      (Complex.abs_re_le_norm _).trans ((slot_bound _ _ _).trans (harmonic_bound s k))
    _ = _ := by norm_num

#print axioms ThermalWords.mode_bound
#print axioms ThermalWords.harmonic_bound
#print axioms ThermalWords.slot_bound
#print axioms ThermalWords.modeCell_bound

end ThermalWords
end
