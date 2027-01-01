import TargetStressTransfer.Original

/-! Construct the tests for the point limit inside the open unit ball. This uses the same normalized smooth bump as GoT.Lib.Band. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
theorem compact_mollifier :
    ∃ f : GoT.Test, mass f = 1 ∧ cost f = 1 ∧
      ∀ n, tsupport (approx f n) ⊆ Metric.ball (0:E4) 1 := by
  let b : ContDiffBump (0:E4) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have sm : ContDiff ℝ ∞ (fun x => ((b.normed volume x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have cs : HasCompactSupport (fun x => ((b.normed volume x : ℝ) : ℂ)) :=
    b.hasCompactSupport_normed.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  let f := cs.toSchwartzMap sm
  refine ⟨f,?_,?_,?_⟩
  · change (∫ x, ((b.normed volume x : ℝ) : ℂ)) = 1
    exact (integral_ofReal (𝕜 := ℂ) (f := b.normed volume)).trans
      (by rw [b.integral_normed];exact Complex.ofReal_one)
  · change (∫ x, ‖((b.normed volume x : ℝ) : ℂ)‖) = 1
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed _)]
    exact b.integral_normed
  · intro n
    apply Set.Subset.trans _ (Metric.closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1))
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have non : b.normed volume ((width n)⁻¹ • x) ≠ 0 := by
      intro z
      apply hx
      rw [approx, unitAt_apply]
      change (width n ^ 4)⁻¹ • ((b.normed volume ((width n)⁻¹ • x) : ℝ) : ℂ) = 0
      rw [z,Complex.ofReal_zero,smul_zero]
    have sub : (width n)⁻¹ • x ∈ Function.support (b.normed volume) := non
    rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (width_pos n)).le] at sub
    rw [Metric.mem_closedBall,dist_zero_right]
    change (width n)⁻¹ * ‖x‖ < 1 / 2 at sub
    rw [← div_eq_inv_mul,div_lt_iff₀ (width_pos n)] at sub
    linarith [width_le n]

end
end TargetStressTransfer

#print axioms TargetStressTransfer.compact_mollifier
