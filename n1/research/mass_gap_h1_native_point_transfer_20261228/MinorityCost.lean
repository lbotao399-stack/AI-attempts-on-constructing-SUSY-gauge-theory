import D4Bridge.PeriodWeights
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! The common part of two positive marginal densities is comparable with the separated reading before integration. The stronger product inequality keeps the input zero cases. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

theorem minority_control {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hm : A * B ≤ C^2) :
    C ≤ min (A+C) (B+C) ∧ min (A+C) (B+C) ≤ 2*C ∧
      (A+C)*(B+C) ≤ C*((A+C)+(B+C)) := by
  refine ⟨le_min (le_add_of_nonneg_left hA) (le_add_of_nonneg_left hB), ?_, by linarith⟩
  by_contra! q
  obtain ⟨r, s⟩ := lt_min_iff.mp q
  have l : C < A := by linarith
  have k : C < B := by linarith
  apply (not_lt_of_ge hm)
  nlinarith only [mul_pos (sub_pos.mpr l) (sub_pos.mpr k),
    mul_nonneg hC (sub_nonneg.mpr l.le), mul_nonneg hC (sub_nonneg.mpr k.le)]


variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F G C : Y → ℝ}

/-- Unnormalized mass shared by two densities on the same configuration space. -/
def sharedIntegral (μ : Measure Y) (F G : Y → ℝ) : ℝ := ∫ y, min (F y) (G y) ∂μ

theorem shared_density_bounds (f : Integrable F μ) (g : Integrable G μ)
    (c : Integrable C μ) (h : ∀ y, C y ≤ min (F y) (G y) ∧ min (F y) (G y) ≤ 2*C y) :
    (∫ y, C y ∂μ) ≤ sharedIntegral μ F G ∧
    sharedIntegral μ F G ≤ 2 * ∫ y, C y ∂μ := by
  have j : Integrable (fun y => min (F y) (G y)) μ := f.inf g
  refine ⟨integral_mono c j (fun y => (h y).1), ?_⟩
  rw [← integral_const_mul]
  exact integral_mono j (c.const_mul 2) fun y => (h y).2

theorem shared_variation (f : Integrable F μ) (g : Integrable G μ) :
    2 * sharedIntegral μ F G =
      (∫ y, F y ∂μ) + (∫ y, G y ∂μ) - ∫ y, |F y - G y| ∂μ := by
  have u : Integrable (fun y => F y + G y) μ := f.add g
  have v : Integrable (fun y => |F y - G y|) μ := (f.sub g).abs
  rw [sharedIntegral, ← integral_const_mul, ← integral_add f g, ← integral_sub u v]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change 2 * min (F y) (G y) = F y + G y - |F y - G y|
    rcases le_total (F y) (G y) with l|l
    · rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    rw [min_eq_right l, abs_of_nonneg (sub_nonneg.mpr l)]
    ring

#print axioms XuGap.NativeSchwartz.minority_control
#print axioms XuGap.NativeSchwartz.sharedIntegral
#print axioms XuGap.NativeSchwartz.shared_density_bounds
#print axioms XuGap.NativeSchwartz.shared_variation
end XuGap.NativeSchwartz
