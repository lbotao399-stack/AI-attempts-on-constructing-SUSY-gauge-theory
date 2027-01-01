import TargetFree.Kernel

/-! Homogeneity along any nonzero ray, using the imported Euclidean slash. -/

namespace TargetFree
open Matrix
noncomputable section

open Paper

variable {x : Axis → ℝ} {t : ℝ}

theorem sqr_scale (t : ℝ) (x : Axis → ℝ) : sqr (t • x) = t^2 * sqr x := by
  simp [sqr,Finset.mul_sum,mul_pow]

theorem reflect_scale (ht : t ≠ 0) (hx : x ≠ 0) :
    reflect (t • x) = reflect x := by
  have a : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have b : (sqr x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqr_pos hx).ne'
  unfold reflect
  suffices proj (t • x) = proj x by rw [this]
  ext i j
  simp only [proj,of_apply,sqr_scale,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp

theorem curl_scale (ht : t ≠ 0) (hx : x ≠ 0) (c : ℝ) :
    curl c (t • x) = ((t : ℂ)⁻¹ ^ 4) • curl c x := by
  have a : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have b : (sqr x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqr_pos hx).ne'
  rw [curl_eq (smul_ne_zero ht hx),curl_eq hx,sqr_scale,Complex.ofReal_mul,
    Complex.ofReal_pow,reflect_scale ht hx,smul_smul]
  congr 1
  field_simp

theorem slash_scale (t : ℝ) (x : Axis → ℝ) :
    slash (t • x) = (t : ℂ) • slash x := by
  unfold slash
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  congr 1
  ring

theorem spin_scale (ht : t ≠ 0) (hx : x ≠ 0) (σ : ℂ) :
    spin (t • x) (coefficient σ (t • x)) =
      ((t : ℂ)⁻¹ ^ 3) • spin x (coefficient σ x) := by
  have a : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have b : (sqr x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqr_pos hx).ne'
  unfold spin coefficient
  rw [sqr_scale,Complex.ofReal_mul,Complex.ofReal_pow,slash_scale,Matrix.smul_mul,
    smul_smul,smul_smul]
  congr 1
  field_simp

end
end TargetFree

#print axioms TargetFree.sqr_scale
#print axioms TargetFree.reflect_scale
#print axioms TargetFree.curl_scale
#print axioms TargetFree.slash_scale
#print axioms TargetFree.spin_scale
