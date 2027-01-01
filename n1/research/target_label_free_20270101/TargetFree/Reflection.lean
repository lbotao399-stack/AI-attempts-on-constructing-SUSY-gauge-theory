import TargetFree.Compound

/-! Orthogonal reflection in the hyperplane normal to a real displacement.
The formula uses a bilinear rank-one matrix over the complex numbers. -/

namespace TargetFree
open Matrix
noncomputable section

def sqr (x : Axis → ℝ) : ℝ := ∑ i, (x i)^2

theorem sqr_pos {x : Axis → ℝ} (hx : x ≠ 0) : 0 < sqr x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

def proj (x : Axis → ℝ) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => (x i : ℂ) * (x j : ℂ) / (sqr x : ℂ)

theorem proj_sq {x : Axis → ℝ} (hx : x ≠ 0) : proj x * proj x = proj x := by
  have r : (sqr x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqr_pos hx).ne'
  ext i j
  rw [mul_apply]
  calc
    _ = ∑ k : Axis, (x i : ℂ) * x j / (sqr x : ℂ)^2 * (x k : ℂ)^2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [proj,of_apply]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      have a : (∑ k, (x k : ℂ)^2) = (sqr x : ℂ) := by simp [sqr]
      rw [a]
      simp only [proj,of_apply]
      field_simp

def reflect (x : Axis → ℝ) : Matrix Axis Axis ℂ := 1 - (2 : ℂ) • proj x

theorem reflect_sq {x : Axis → ℝ} (hx : x ≠ 0) : reflect x * reflect x = 1 := by
  simp only [reflect,sub_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,proj_sq hx]
  module

theorem reflect_unit {x : Axis → ℝ} (hx : x ≠ 0) : IsUnit (reflect x) :=
  IsUnit.of_mul_eq_one _ (reflect_sq hx)

theorem scale_unit {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {s : ℂ} (hs : s ≠ 0) (hA : IsUnit A) : IsUnit (s • A) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hA ⊢
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ hs) hA

end
end TargetFree

#print axioms TargetFree.sqr
#print axioms TargetFree.sqr_pos
#print axioms TargetFree.proj
#print axioms TargetFree.proj_sq
#print axioms TargetFree.reflect
#print axioms TargetFree.reflect_sq
#print axioms TargetFree.reflect_unit
#print axioms TargetFree.scale_unit
