import ExactContacts.Clover

/-!
# A noncentral link strictly inside the physical collar

Use a rational point of the unit circle. The proof of positivity tests
the original convolution at the identity with its actual Haar measure.
-/

noncomputable section
open MeasureTheory
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
  XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeAdmissionU01
namespace ExactContacts

theorem inner_collar (A : Mat2) (h : (240 : ℝ)^2 * (2 - traceReal A) < 1) :
    0 < collar A := by
  let f : SU2 → ℝ := fun v => cutoffBump (fundamental v) * cutoffBump (star A * fundamental v)
  have hf : Continuous f :=
    (cutoffBump_continuous.comp fundamental_continuous).mul
      (cutoffBump_continuous.comp (continuous_const.mul fundamental_continuous))
  have hp : 0 ≤ f := fun _ => mul_nonneg (bump_nonnegative _) (bump_nonnegative _)
  have ht : traceReal (star A) = traceReal A := by
    rw [traceReal, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    rfl
  have ho : f 1 ≠ 0 := by
    change cutoffBump (1 : Mat2) * cutoffBump (star A * 1) ≠ 0
    rw [mul_one]
    apply mul_ne_zero
    · simp [cutoffBump, traceReal, Matrix.trace, Fin.sum_univ_two]
    · rw [cutoffBump, ht, if_pos h]
      exact (Real.exp_pos _).ne'
  exact integral_pos_of_integrable_nonneg_nonzero hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) hp ho

def testLink : Mat2 :=
  !![999999/1000001,2000/1000001; -2000/1000001,999999/1000001]

theorem test_special : testLink ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [testLink, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply,
        map_ofNat]
  · norm_num [testLink, Matrix.det_fin_two]

/-- Same link, same margin for every lattice size and every coupling. -/
theorem witness : ∃ u : SU2,
    (240 : ℝ)^2 * (2 - traceReal (fundamental u)) < 1 ∧
    4 - traceReal (fundamental u) ^ 2 = 16000000 / 1000002000001 := by
  obtain ⟨u,e⟩ := XuGap.ActualSU2HaarU01.mat_surjective_special testLink test_special
  refine ⟨u, ?_⟩
  rw [show fundamental u = testLink from e]
  norm_num [testLink, traceReal, Matrix.trace, Fin.sum_univ_two, Complex.div_re, Complex.normSq_apply]

end ExactContacts
