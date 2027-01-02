import TargetThinPressure.Edge
import TargetThinPressure.Gram

/-! Inflating one row changes the product of caps by exactly one factor. Previously charged rows may be visited again. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

def grow (i : ι) (u : ℝ) (b : ι → ℝ) (k : ι) :=
  (if k = i then 1 + u else 1) * b k

omit [Fintype ι] in
theorem grow_ge {b : ι → ℝ} (hb : ∀ i, 1 ≤ b i) {u : ℝ} (hu : 0 ≤ u) (i k : ι) :
    1 ≤ grow i u b k := by
  apply one_le_mul_of_one_le_of_one_le _ (hb k)
  split <;> simp [hu]

theorem grow_prod (i : ι) (u : ℝ) (b : ι → ℝ) :
    ∏ k, grow i u b k = (1 + u) * ∏ k, b k := by
  simp only [grow, Finset.prod_mul_distrib]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem vec_smul (t : ℝ) (R : Matrix ι ι ℂ) (i : ι) : vec (t • R) i = t • vec R i := by
  ext j
  simp [vec]

theorem update_row {b : ι → ℝ} (hb : ∀ k, 1 ≤ b k)
    (hB : ∀ k, ‖vec (A * R) k‖ ≤ b k) {z : ℂ} {u : ℝ}
    (i j : ι) (hz : ‖z‖ * ‖vec R j‖ ≤ u) (k : ι) :
    ‖vec ((A + single i j z) * R) k‖ ≤ grow i u b k := by
  rw [add_mul]
  by_cases he : k = i
  · subst k
    have e : vec (A * R + single i j z * R) i = vec (A * R) i + z • vec R j := by
      ext x
      simp [vec, single_mul_apply_same]
    rw [e,grow, if_pos rfl,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add (hB i) ?_)
    rw [norm_smul]
    exact hz.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ ‖z‖ * ‖vec R j‖).trans hz) (hb i))
  · have e : vec (A * R + single i j z * R) k = vec (A * R) k := by
      ext x
      simp [vec, single_mul_apply_of_ne _ _ _ _ _ he]
    rw [e,grow, if_neg he,one_mul]
    exact hB k

end
end TargetThinPressure

#print axioms TargetThinPressure.grow
#print axioms TargetThinPressure.grow_ge
#print axioms TargetThinPressure.grow_prod
#print axioms TargetThinPressure.vec_smul
#print axioms TargetThinPressure.update_row
