-- SPDX-License-Identifier: Apache-2.0
import WilsonBridge
import Mathlib.Analysis.Calculus.BumpFunction.Normed

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills Filter MeasureTheory Metric Set
open scoped Topology ContDiff

/-- A normalized positive separated test measures the value of a continuous
    kernel to a prescribed accuracy in an arbitrarily small neighborhood. -/
theorem public_wilson_point_test {n : ℕ} {K : Points n → ℂ}
    (cont : ContinuousOn K (WilsonFamily.separated n)) {x : Points n}
    (sep : x ∈ WilsonFamily.separated n) {r ε : ℝ} (rad : 0 < r) (err : 0 < ε) :
    ∃ t : WilsonFamily.SeparatedTest n,
      tsupport t ⊆ ball x r ∧ (∀ y, 0 ≤ (t y).re ∧ (t y).im = 0) ∧
      (∫ y, t y) = 1 ∧ dist (∫ y, t y * K y) (K x) < ε := by
  have domain := (WilsonFamily.separated n).isOpen.mem_nhds sep
  have point := (cont x sep).continuousAt domain
  obtain ⟨δ,pos,small⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem domain (ball_mem_nhds x rad))
      (point.tendsto (ball_mem_nhds (K x) (half_pos err))))
  let b : ContDiffBump x := ⟨δ/2, δ, half_pos pos, half_lt_self pos⟩
  let t : WilsonFamily.SeparatedTest n := ⟨Complex.ofRealCLM ∘ b.normed volume,
    Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (μ := volume)),
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero, by
      apply (tsupport_comp_subset Complex.ofReal_zero (b.normed volume)).trans
      rw [b.tsupport_normed_eq]
      exact fun y hy => (small hy).1.1⟩
  have supp : tsupport t ⊆ closedBall x δ := by
    apply (tsupport_comp_subset Complex.ofReal_zero (b.normed volume)).trans
    rw [b.tsupport_normed_eq]
  have value (y : Points n) : t y = ((b.normed volume y : ℝ) : ℂ) := rfl
  have one : (∫ y, t y) = 1 := by
    simp only [value,integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
  refine ⟨t, fun _ hy => (small (supp hy)).1.2,
    fun y => ⟨b.nonneg_normed _,rfl⟩,one,?_⟩
  have intK : Integrable (fun y => t y * K y) := YM.Test.smearing t cont
  have intC : Integrable (fun y => t y * K x) :=
    (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).mul_const _
  rw [dist_eq_norm,← one_mul (K x),← one,← integral_mul_const,← integral_sub intK intC]
  apply lt_of_le_of_lt _ (half_lt_self err)
  calc
    _ ≤ ∫ y, b.normed volume y * (ε/2) := by
      apply norm_integral_le_of_norm_le (b.integrable_normed.mul_const _) (Eventually.of_forall ?_)
      intro y
      rw [← mul_sub,value,norm_mul,Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed _)]
      by_cases hy : b.normed volume y = 0
      · simp [hy]
      have mem : y ∈ closedBall x δ := by
        apply Metric.ball_subset_closedBall
        exact b.support_normed_eq (μ:=volume) ▸ (show y ∈ Function.support (b.normed volume) from hy)
      apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed _)
      simpa only [← dist_eq_norm] using (le_of_lt (show dist (K y) (K x) < ε/2 from (small mem).2))
    _ = _ := by rw [integral_mul_const,b.integral_normed,one_mul]

end OctoberRecovery
#print axioms OctoberRecovery.public_wilson_point_test
