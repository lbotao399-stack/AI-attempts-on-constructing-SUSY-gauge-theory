import WilsonMoment.Tilt

/-! Integrate over all positive bonds at fixed predictor. The moment is a power indexed by distinct active keys and is independent of the predictor. -/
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

theorem product_moment :
    (∫ V, law β κ Q V * Real.exp (a * fluctuation V Q s) ∂linkMeasure m) =
      (normalizer (β*κ-2*a) 1 / normalizer β κ)^s.card := by
  simp_rw [tilt]
  unfold linkMeasure
  rw [integral_fintype_prod_eq_prod (E:=fun _ : Link m => SU2)
    (fun e v => tiltedBond β κ Q s a e v)]
  simp_rw [one_bond]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

theorem moment_upper (ha : 0 ≤ a) (ht : 2*a < β*κ) :
    (∫ V, law β κ Q V * Real.exp (a * fluctuation V Q s) ∂linkMeasure m) ≤
      (Real.sqrt ((β*κ/(β*κ-2*a))^3))^s.card := by
  rw [product_moment]
  apply pow_le_pow_left₀ (positive_ratio _ _ _).le
  rw [coefficient β κ]
  exact ratio _ (sub_pos.mpr ht) (sub_le_self _ (by positivity))

theorem quarter (ht : 0 < β*κ) :
    (∫ V, law β κ Q V * Real.exp (β*κ/4 * fluctuation V Q s) ∂linkMeasure m) ≤
      (Real.sqrt 8)^s.card := by
  rw [product_moment]
  apply pow_le_pow_left₀ (positive_ratio _ _ _).le
  rw [coefficient β κ,show β*κ-2*(β*κ/4)=β*κ/2 by ring]
  exact ratio_half _ ht

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.product_moment
#print axioms XuGap.WilsonMoment.moment_upper
#print axioms XuGap.WilsonMoment.quarter
