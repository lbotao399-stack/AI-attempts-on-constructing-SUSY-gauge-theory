import WilsonMoment.Test

/-! Pay the fluctuation by its exact marginal. Up to the specified exponent, log cost is linear in the tilting parameter and vanishes with it. -/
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

theorem exp_ratio {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (h : 4*b ≤ t) :
    Real.sqrt ((t/(t-2*b))^3) ≤ Real.exp (6*b/t) := by
  have hpos : 0 < t-2*b := by linarith
  have e : t/(t-2*b) ≤ Real.exp (4*b/t) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(Real.exp_pos _).le,(pow_le_pow_left₀ (by positivity) e 3).trans (le_of_eq ?_)⟩
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  ring

theorem bound (ht : 0 < β*κ) (ha : 0 ≤ a) (h : 4*a ≤ β*κ) :
    (∫ V, law β κ Q V * Real.exp (a * fluctuation V Q s) ∂linkMeasure m) ≤
      Real.exp ((s.card:ℝ)*(6*a/(β*κ))) := by
  refine (moment_upper β κ Q s a ha (by linarith)).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (exp_ratio ht ha h) _

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.exp_ratio
#print axioms XuGap.WilsonMoment.bound
