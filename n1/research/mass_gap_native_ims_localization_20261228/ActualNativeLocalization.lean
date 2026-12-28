import Mathlib
namespace XuGap.ActualNativeLocalization
noncomputable section
open scoped BigOperators
variable {I J V:Type*} [Fintype I] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An actual partition-square (not a disjoint projection) in counting norm. -/
theorem partition_square (χ:J→I→ℝ) (hχ:∀ x,∑ j,(χ j x)^2=1) (u:I→V) :
    ∑ j:J,∑ x:I,‖χ j x • u x‖^2=∑ x:I,‖u x‖^2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.sum_mul,hχ,one_mul]

omit [NormedSpace ℝ V] in
theorem norm_add_square (x y:V) : ‖x+y‖^2≤2*(‖x‖^2+‖y‖^2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

omit [Fintype J] in
theorem operator_split (χ:J→I→ℝ) (K:I→I→V→L[ℝ] V) (u:I→V)
    (j:J) (x:I) :
    (∑ y:I,K x y (χ j y • u y))=
      χ j x • (∑ y:I,K x y (u y))+
      ∑ y:I,(χ j y-χ j x) • K x y (u y) := by
  simp_rw [map_smul,sub_smul,Finset.sum_sub_distrib,Finset.smul_sum]
  abel

theorem localization_energy (χ:J→I→ℝ) (hχ:∀ x,∑ j,(χ j x)^2=1)
    (K:I→I→V→L[ℝ] V) (u:I→V) (δ:ℝ) (_hδ:0≤δ)
    (herr:∑ j:J,∑ x:I,‖∑ y:I,(χ j y-χ j x) • K x y (u y)‖^2≤
      δ^2*∑ x:I,‖u x‖^2) :
    ∑ j:J,∑ x:I,‖∑ y:I,K x y (χ j y • u y)‖^2≤
      2*(∑ x:I,‖∑ y:I,K x y (u y)‖^2)+2*δ^2*∑ x:I,‖u x‖^2 := by
  calc
    _≤∑ j:J,∑ x:I,2*(‖χ j x • (∑ y:I,K x y (u y))‖^2+
      ‖∑ y:I,(χ j y-χ j x) • K x y (u y)‖^2):=by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro x hx
      rw [operator_split]
      exact norm_add_square _ _
    _=2*(∑ x:I,‖∑ y:I,K x y (u y)‖^2)+
      2*(∑ j:J,∑ x:I,‖∑ y:I,(χ j y-χ j x) • K x y (u y)‖^2):=by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib,partition_square χ hχ]
      ring
    _≤_:=by linarith only [herr]

#print axioms partition_square
#print axioms norm_add_square
#print axioms operator_split
#print axioms localization_energy
end
end XuGap.ActualNativeLocalization
