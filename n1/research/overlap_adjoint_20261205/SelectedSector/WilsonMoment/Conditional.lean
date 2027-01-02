import WilsonMoment.Cost

/-! Retain the physical support and separate input energy from the exact normalized noise expense at a fixed supported tag. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851
open BlockNoise (law weight normalizer)
open MeasureTheory Filter
open PhysicalComparison (fluctuation)
open scoped Classical
variable (β κ : ℝ) {m : ℕ} (Q : Config m) (s : Finset (Link m)) (a : ℝ)
open PatchGap (Plaquette)
open PhysicalComparison (energy bonds)
variable (region : Finset (Plaquette m))
variable [NeZero m]
variable {E r D : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (ht : 0 < β*κ) (h : 4*(r*D) ≤ β*κ)
    (hE : ∀ V, energy V region ≤ E + D*fluctuation V Q (bonds region))

include hr hE in
theorem conditional :
    (∫ V, law β κ Q V * test r region V ∂linkMeasure m) ≤
      Real.exp (r*E) * (normalizer (β*κ-2*(r*D)) 1 / normalizer β κ)^(bonds region).card := by
  rw [← product_moment β κ Q (bonds region) (r*D),← integral_const_mul]
  refine integral_mono (compact_int ((BlockNoise.fixed β κ Q).mul (test_cont r region)))
    ((compact_int ((BlockNoise.fixed β κ Q).mul
      (continuous_const.mul (noise_cont Q (bonds region))).rexp)).const_mul _) ?_
  intro V
  dsimp only
  rw [mul_left_comm,← Real.exp_add,test]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (BlockNoise.law_positive _ _ _ _).le
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (hE V) hr

include hr hd ht h hE in
theorem conditional_bound :
    (∫ V, law β κ Q V * test r region V ∂linkMeasure m) ≤
      Real.exp ((bonds region).card*(6*(r*D)/(β*κ))) * Real.exp (r*E) := by
  refine (conditional β κ Q region hr hE).trans ?_
  rw [mul_comm _ (Real.exp (r*E))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← product_moment β κ Q (bonds region) (r*D)]
  exact bound β κ Q _ _ ht (mul_nonneg hr hd) h

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.conditional
#print axioms XuGap.WilsonMoment.conditional_bound
