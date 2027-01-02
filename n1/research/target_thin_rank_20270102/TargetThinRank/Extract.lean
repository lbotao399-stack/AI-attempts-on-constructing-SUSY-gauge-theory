import TargetThinRank.Triangular

/-! Row estimates from one bounded dual family and the earlier columns alone. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {ν : ℕ} {B : ℝ}

def triangular (U : Fin ν → E) (P : Fin ν → E →L[ℂ] ℂ) (B : ℝ) : Prop :=
  ∀ i, ‖P i‖ ≤ B ∧ P i (U i) = 1 ∧
    (∀ j, i < j → P i (U j) = 0) ∧ ∀ j, j < i → ‖P i (U j)‖ ≤ B

theorem row_identity {U : Fin ν → E} {P : Fin ν → E →L[ℂ] ℂ}
    (h : triangular U P B) (a : Fin ν → ℂ) (i : Fin ν) :
    P i (synthesis U a) = a i + ∑ j ∈ Finset.Iio i, a j * P i (U j) := by
  change P i (∑ j, a j • U j) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  have r := Finset.sum_subset (f := fun j => a j * P i (U j))
    (Finset.subset_univ (insert i (Finset.Iio i))) (by
      intro j _ nj
      simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at nj
      rw [(h i).2.2.1 j (lt_of_le_of_ne (le_of_not_gt nj.2) (Ne.symm nj.1)),mul_zero])
  rw [← r,Finset.sum_insert (by simp),(h i).2.1,mul_one]

theorem triangular_lower {U : Fin ν → E} {P : Fin ν → E →L[ℂ] ℂ}
    (h : triangular U P B) (pos : 0 ≤ B) : lower U ((1+B)^ν)⁻¹ := by
  intro a
  rw [inv_mul_le_iff₀ (by positivity)]
  apply all_rows pos (norm_nonneg _)
  intro i
  have t := row_identity h a i
  conv_lhs => rw [eq_sub_iff_add_eq.mpr t.symm]
  rw [mul_add,Finset.mul_sum]
  apply (norm_sub_le ..).trans
  apply add_le_add (((P i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h i).1 (norm_nonneg _)))
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((h i).2.2.2 j (Finset.mem_Iio.mp hj)) (norm_nonneg _)

end
end TargetThinRank

#print axioms TargetThinRank.triangular
#print axioms TargetThinRank.row_identity
#print axioms TargetThinRank.triangular_lower
