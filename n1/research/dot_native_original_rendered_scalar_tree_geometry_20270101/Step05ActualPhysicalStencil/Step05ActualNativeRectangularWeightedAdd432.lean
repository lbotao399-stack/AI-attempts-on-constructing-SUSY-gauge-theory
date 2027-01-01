import Step05ActualNativeRectangularWeightedMatrix432

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
variable {X I J:Type}[PseudoMetricSpace X][Fintype I][Fintype J]

def rawTopNativeRectCap432(a:I→X)(b:J→X)(ρ:ℝ)(A:Matrix I J ℝ)(C:ℝ):Prop:=
  0≤C∧(∀i,∑j:J,rawTopNativeRectWeight432 a b ρ A i j≤C)∧
    (∀j,∑i:I,rawTopNativeRectWeight432 a b ρ A i j≤C)

theorem rawTopNativeRectCapAdd432(a:I→X)(b:J→X)(ρ:ℝ)(A B:Matrix I J ℝ)(C D:ℝ)
    (hA:rawTopNativeRectCap432 a b ρ A C)(hB:rawTopNativeRectCap432 a b ρ B D):
    rawTopNativeRectCap432 a b ρ (A+B) (C+D):=by
  have hp(i:I)(j:J):rawTopNativeRectWeight432 a b ρ (A+B) i j≤
      rawTopNativeRectWeight432 a b ρ A i j+rawTopNativeRectWeight432 a b ρ B i j:=by
    unfold rawTopNativeRectWeight432
    rw [←mul_add,Matrix.add_apply]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_nonneg _)
  refine ⟨add_nonneg hA.1 hB.1,?_,?_⟩
  · intro i
    refine (Finset.sum_le_sum (fun j _=>hp i j)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hA.2.1 i) (hB.2.1 i)
  · intro j
    refine (Finset.sum_le_sum (fun i _=>hp i j)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hA.2.2 j) (hB.2.2 j)

theorem rawTopNativeRectCapMono432(a:I→X)(b:J→X)(ρ:ℝ)(A:Matrix I J ℝ)(C D:ℝ)
    (hA:rawTopNativeRectCap432 a b ρ A C)(hCD:C≤D):
    rawTopNativeRectCap432 a b ρ A D:=
  ⟨hA.1.trans hCD,fun i=>(hA.2.1 i).trans hCD,fun j=>(hA.2.2 j).trans hCD⟩

theorem rawTopNativeRectCapSMul432(a:I→X)(b:J→X)(ρ s:ℝ)(A:Matrix I J ℝ)(C:ℝ)
    (hA:rawTopNativeRectCap432 a b ρ A C):
    rawTopNativeRectCap432 a b ρ (s•A) (|s| *C):=by
  have hp(i:I)(j:J):rawTopNativeRectWeight432 a b ρ (s•A) i j=|s| *rawTopNativeRectWeight432 a b ρ A i j:=by
    unfold rawTopNativeRectWeight432
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
    ring
  refine ⟨mul_nonneg (abs_nonneg _) hA.1,?_,?_⟩
  · intro i
    simp_rw [hp,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.2.1 i) (abs_nonneg _)
  · intro j
    simp_rw [hp,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.2.2 j) (abs_nonneg _)

theorem rawTopNativeRectCapTranspose432(a:I→X)(b:J→X)(ρ:ℝ)(A:Matrix I J ℝ)(C:ℝ)
    (hA:rawTopNativeRectCap432 a b ρ A C):rawTopNativeRectCap432 b a ρ Aᵀ C:=by
  refine ⟨hA.1,?_,?_⟩
  · intro j
    simpa only [rawTopNativeRectWeightTranspose432] using hA.2.2 j
  · intro i
    simpa only [rawTopNativeRectWeightTranspose432] using hA.2.1 i

theorem rawTopNativeRectCapProduct432{K:Type}[Fintype K](a:I→X)(b:J→X)(c:K→X)(ρ:ℝ)(hρ:0≤ρ)
    (A:Matrix I J ℝ)(B:Matrix J K ℝ)(C D:ℝ)
    (hA:rawTopNativeRectCap432 a b ρ A C)(hB:rawTopNativeRectCap432 b c ρ B D):
    rawTopNativeRectCap432 a c ρ (A*B) (C*D):=
  ⟨mul_nonneg hA.1 hB.1,rawTopNativeRectWeightRowsProduct432 a b c ρ hρ A B C D hA.1 hB.1 hA.2.1 hB.2.1,
    rawTopNativeRectWeightColsProduct432 a b c ρ hρ A B C D hA.1 hB.1 hA.2.2 hB.2.2⟩

theorem rawTopNativeRectCapOne432[DecidableEq I](a:I→X)(ρ:ℝ):rawTopNativeRectCap432 a a ρ (1:Matrix I I ℝ) 1:=by
  have hp(i j:I):rawTopNativeRectWeight432 a a ρ (1:Matrix I I ℝ) i j=(if i=j then 1 else 0):=by
    by_cases h:i=j
    · subst j;simp [rawTopNativeRectWeight432]
    · simp [rawTopNativeRectWeight432,Matrix.one_apply_ne h,h]
  refine ⟨by norm_num,?_,?_⟩
  · intro i;simp_rw [hp];simp
  · intro j;simp_rw [hp];simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectCapProduct432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectCapOne432

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {X I J:Type}[PseudoMetricSpace X][Fintype I][Fintype J]
theorem rawTopNativeRectCapDowngrade432(a:I→X)(b:J→X)(ρ σ:ℝ)(hσ:σ≤ρ)(A:Matrix I J ℝ)(C:ℝ)
    (hA:rawTopNativeRectCap432 a b ρ A C):rawTopNativeRectCap432 a b σ A C:=by
  have h(i:I)(j:J):rawTopNativeRectWeight432 a b σ A i j≤rawTopNativeRectWeight432 a b ρ A i j:=by
    unfold rawTopNativeRectWeight432
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ dist_nonneg)) (abs_nonneg _)
  exact ⟨hA.1,fun i=>(Finset.sum_le_sum (fun j _=>h i j)).trans (hA.2.1 i),
    fun j=>(Finset.sum_le_sum (fun i _=>h i j)).trans (hA.2.2 j)⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectCapDowngrade432
