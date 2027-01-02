import WilsonMoment.Mean

/-! Change the parameter only on the specified physical links. All links retain their original common denominator. -/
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

def tiltedBond (e : Link m) (v : SU2) :=
  weight (if e ∈ s then β*κ-2*a else β*κ) 1 (v*(Q e)⁻¹) / normalizer β κ

theorem tilt (V : Config m) :
    law β κ Q V * Real.exp (a * fluctuation V Q s) = ∏ e, tiltedBond β κ Q s a e (V e) := by
  unfold law fluctuation
  rw [Finset.mul_sum,Real.exp_sum,
    show s = (Finset.univ.filter (fun e => e ∈ s)) by simp]
  simp only [Finset.prod_filter,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [tiltedBond,TreeSlice.noise]
  by_cases h : e ∈ s
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,h,if_true,weight,div_mul_eq_mul_div,← Real.exp_add,mul_one]
    congr 2
    ring
  simp [h,weight]

theorem one_bond (e : Link m) :
    (∫ v, tiltedBond β κ Q s a e v ∂gaugeHaar) =
      if e ∈ s then normalizer (β*κ-2*a) 1 / normalizer β κ else 1 := by
  haveI := TreePaths.right
  unfold tiltedBond
  rw [integral_div,integral_mul_right_eq_self (weight _ 1) (Q e)⁻¹]
  by_cases h : e ∈ s
  · rw [if_pos h,if_pos h]
    rfl
  rw [if_neg h,if_neg h,← show normalizer (β*κ) 1 =
    ∫ v, weight (β*κ) 1 v ∂gaugeHaar from rfl,← coefficient]
  exact div_self (BlockNoise.positive _ _).ne'

theorem positive_ratio : 0 < normalizer (β*κ-2*a) 1 / normalizer β κ :=
  div_pos (BlockNoise.positive _ _) (BlockNoise.positive _ _)

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.tiltedBond
#print axioms XuGap.WilsonMoment.tilt
#print axioms XuGap.WilsonMoment.one_bond
#print axioms XuGap.WilsonMoment.positive_ratio
