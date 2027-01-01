import TargetStressTransfer.Increment
import TargetStressTransfer.Moment

/-! One subtraction of the translated matrix element controls the full remainder. The kernel can be complex and need not be positive. -/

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
omit [CompleteSpace H] in
theorem by_entry {A : Op} {C : ℝ} (p : 0 ≤ C)
    (h : ∀ v w : H, ‖⟪v,A w⟫_ℂ‖ ≤ ‖v‖ * (C * ‖w‖)) :
    ‖A‖ ≤ C := by
  apply A.opNorm_le_bound p
  intro w
  by_cases e : A w = 0
  · rw [e,norm_zero]
    positivity
  have a := h (A w) w
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    sq] at a
  exact le_of_mul_le_mul_left a (norm_pos_iff.mpr e)

theorem deviation (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op}
    (h : supported U F A) {G : ℝ} (p : 0 ≤ G)
    (a : ∀ μ, ‖changeBy (momentum U F μ) A‖ ≤ G)
    {f : GoT.Test} (m : mass f = 1) :
    ‖average U A f - A‖ ≤ 4 * moment f * G := by
  apply by_entry (mul_nonneg (mul_nonneg (by norm_num) (moment_nonneg f)) p)
  intro v w
  let C := 4 * (‖v‖ * (G * ‖w‖))
  have eq : (∫ x, f x * ⟪v,A w⟫_ℂ) = ⟪v,A w⟫_ℂ := by
    rw [integral_mul_const,show (∫ x, f x) = 1 from m,one_mul]
  rw [sub_apply,inner_sub_right,average_entry,← eq,
    ← integral_sub (scalar_integrable U _ _ _ _) (f.integrable.mul_const _)]
  refine (norm_integral_le_of_norm_le ((moment_integrable f).mul_const C) ?_).trans_eq ?_
  · filter_upwards with x
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left (increment U sp h p a v w x) (norm_nonneg _)).trans_eq
      (by dsimp [C];ring)
  · rw [integral_mul_const]
    unfold moment C
    ring

theorem displacement (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op}
    (h : supported U F A) {G : ℝ} (p : 0 ≤ G)
    (a : ∀ μ, ‖changeBy (momentum U F μ) A‖ ≤ G)
    {f : GoT.Test} (m : mass f = 1) {R : ℝ} (r : 0 < R) :
    ‖average U A (unitAt f r) - A‖ ≤ R * (4 * moment f * G) := by
  refine (deviation U sp h p a ((unit_mass f r).trans m)).trans_eq ?_
  rw [unit_moment]
  ring

end
end TargetStressTransfer

#print axioms TargetStressTransfer.by_entry
#print axioms TargetStressTransfer.deviation
#print axioms TargetStressTransfer.displacement
