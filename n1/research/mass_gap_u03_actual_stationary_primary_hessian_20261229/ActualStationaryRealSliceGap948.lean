import XuGap.NativeGWMatrixProjection947
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Original finite stationary Hessian coercivity is real, on a
true tree-slice coordinate space. Complexification of the SAME
matrix preserves the gap used by the native inverse decay theorem. -/
noncomputable section
namespace XuGap.ActualStationaryRealSliceGap948
open scoped Matrix InnerProductSpace BigOperators
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

def realPart (v : EuclideanSpace ℂ I) : EuclideanSpace ℝ I :=
  (WithLp.equiv 2 (I→ℝ)).symm (fun i => (v i).re)
def imagPart (v : EuclideanSpace ℂ I) : EuclideanSpace ℝ I :=
  (WithLp.equiv 2 (I→ℝ)).symm (fun i => (v i).im)

omit [DecidableEq I] in
theorem split_norm (v : EuclideanSpace ℂ I) :
    ‖v‖^2=‖realPart v‖^2+‖imagPart v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖v i‖^2=‖(v i).re‖^2+‖(v i).im‖^2
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

def complexification (A : Matrix I I ℝ) : Matrix I I ℂ := A.map Complex.ofReal

theorem realPart_action (A : Matrix I I ℝ) (v : EuclideanSpace ℂ I) :
    realPart (Matrix.toEuclideanLin (complexification A) v) = Matrix.toEuclideanLin A (realPart v) := by
  ext i
  simp only [realPart,Matrix.toEuclideanLin_apply]
  change (((complexification A).mulVec (fun j=>v j)) i).re = (A.mulVec (fun j=>(v j).re)) i
  simp [Matrix.mulVec,dotProduct,complexification,Complex.re_sum,Complex.mul_re]

theorem imagPart_action (A : Matrix I I ℝ) (v : EuclideanSpace ℂ I) :
    imagPart (Matrix.toEuclideanLin (complexification A) v) = Matrix.toEuclideanLin A (imagPart v) := by
  ext i
  simp only [imagPart,Matrix.toEuclideanLin_apply]
  change (((complexification A).mulVec (fun j=>v j)) i).im = (A.mulVec (fun j=>(v j).im)) i
  simp [Matrix.mulVec,dotProduct,complexification,Complex.im_sum,Complex.mul_im]

theorem real_gap (A : Matrix I I ℝ) (γ : ℝ) (_hγ : 0<γ)
    (h : ∀ v : EuclideanSpace ℝ I, γ*‖v‖^2 ≤ ⟪v,Matrix.toEuclideanLin A v⟫_ℝ) :
    ∀ v : EuclideanSpace ℝ I, γ*‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖ := by
  intro v
  by_cases hv : v=0
  · simp [hv]
  · have p : 0<‖v‖ := norm_pos_iff.mpr hv
    have e := real_inner_le_norm v (Matrix.toEuclideanLin A v)
    have f := (h v).trans e
    apply (le_of_mul_le_mul_left _ p)
    nlinarith only [f]

theorem same_complex_gap (A : Matrix I I ℝ) (γ : ℝ) (hγ : 0<γ)
    (h : ∀ v : EuclideanSpace ℝ I, γ*‖v‖^2 ≤ ⟪v,Matrix.toEuclideanLin A v⟫_ℝ)
    (v : EuclideanSpace ℂ I) : γ*‖v‖ ≤ ‖Matrix.toEuclideanLin (complexification A) v‖ := by
  have r := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) (real_gap A γ hγ h (realPart v)) 2
  have i := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) (real_gap A γ hγ h (imagPart v)) 2
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,split_norm v,split_norm (Matrix.toEuclideanLin (complexification A) v), realPart_action,imagPart_action]
  rw [mul_pow] at r i
  linarith only [r,i]

end XuGap.ActualStationaryRealSliceGap948
end

#print axioms XuGap.ActualStationaryRealSliceGap948.split_norm
#print axioms XuGap.ActualStationaryRealSliceGap948.realPart_action
#print axioms XuGap.ActualStationaryRealSliceGap948.imagPart_action
#print axioms XuGap.ActualStationaryRealSliceGap948.real_gap
#print axioms XuGap.ActualStationaryRealSliceGap948.same_complex_gap
