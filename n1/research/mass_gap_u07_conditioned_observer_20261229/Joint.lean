import PairObserver.Radial
import PairObserver.Reduction

/-! Arbitrary joint masks with a first-order zero at the double origin. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (E : Resolution ι σ) (A : Matrix ι ι ℂ) (x y : vec ι)
variable (f : σ → ℝ)

def weightedVariation : ℝ :=
  ∑ i, ∑ j, max (f i) (f j) * ‖entry E A x y i j‖

theorem joint_nonneg (h : ∀ i, 0 ≤ f i) :
    0 ≤ weightedVariation E A x y f :=
  sum_nonneg fun i _ => sum_nonneg fun _ _ =>
    mul_nonneg ((h i).trans (le_max_left _ _)) (norm_nonneg _)

theorem joint_le :
    weightedVariation E A x y f ≤ variation E (diagonal E f * A) x y +
      variation E (A * diagonal E f) x y := by
  rw [variation,variation,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [entry_left,entry_right,norm_mul,norm_mul,← add_mul,Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (norm_nonneg _)
  · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

def markedSum (g : σ → σ → ℂ) :=
  ∑ i, ∑ j, g i j * entry E A x y i j

theorem unmarked :
    markedSum E A x y (fun _ _ => 1) = ⟪x,act A y⟫_ℂ := by
  have c : (∑ j, act A (act (E.P j) y)) = act A y := by
    unfold act
    rw [← map_sum]
    exact congrArg (Matrix.toEuclideanLin A) (E.resolve y)
  simp only [markedSum,one_mul,entry,← inner_sum,c,← sum_inner,E.resolve]

theorem mask_error (g : σ → σ → ℂ) (g₀ : ℂ) (L : ℝ)
    (h : ∀ i j, ‖g i j - g₀‖ ≤ L * max (f i) (f j)) :
    ‖markedSum E A x y g - g₀ * ⟪x,act A y⟫_ℂ‖ ≤
      L * weightedVariation E A x y f := by
  rw [← unmarked E A x y,markedSum,markedSum,Finset.mul_sum,← sum_sub_distrib,
    weightedVariation,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [one_mul,← sub_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)

#print axioms PairObserver.weightedVariation
#print axioms PairObserver.joint_nonneg
#print axioms PairObserver.joint_le
#print axioms PairObserver.markedSum
#print axioms PairObserver.unmarked
#print axioms PairObserver.mask_error

end PairObserver
end
