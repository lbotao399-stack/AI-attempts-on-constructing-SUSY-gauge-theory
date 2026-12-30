import GroupedPaths.ContinuedPair

/-! Sum over a designated block of physical columns. Costs on the first and the last factor can be taken in the directions actually used. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ}

variable {k t : Type}

theorem Paths.mul_over [Fintype m] [Fintype t] (A : Paths Ω α l m)
    (B : Paths Ω α m n) (e : t → n) {b : ℝ}
    (hB : ∀ u, ∑ j, B.price u (e j) ≤ b) (i : l) :
    ∑ j, (A.mul B).price i (e j) ≤ A.row i * b := by
  rw [Paths.mul_price, Paths.row]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hB u) (A.nonneg i u)

theorem Paths.triple_over [Fintype m] [Fintype k] [Fintype t] (A : Paths Ω α l m)
    (B : Paths Ω α m k) (C : Paths Ω α k n) (e : t → n) {b c : ℝ}
    (hc : 0 ≤ c) (hB : B.cap b) (hC : ∀ u, ∑ j, C.price u (e j) ≤ c) (i : l) :
    ∑ j, ((A.mul B).mul C).price i (e j) ≤ A.row i * b * c :=
  ((A.mul B).mul_over C e hC i).trans (mul_le_mul_of_nonneg_right (A.mul_row B hB i) hc)

theorem Paths.triple_reverse [Fintype m] [Fintype k] [Fintype t] (A : Paths Ω α l m)
    (B : Paths Ω α m k) (C : Paths Ω α k n) (e : t → l) {b a : ℝ}
    (ha : 0 ≤ a) (hB : B.transpose.cap b) (hA : ∀ u, ∑ j, A.price (e j) u ≤ a) (i : n) :
    ∑ j, ((A.mul B).mul C).price (e j) i ≤ C.transpose.row i * b * a := by
  have h := C.transpose.triple_over B.transpose A.transpose e ha hB hA i
  simpa only [Paths.mul_price, Paths.transpose_price, ← Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.transpose_apply] using h

theorem reflected_block {u v : t → ℝ} [Fintype t] {d : ℝ} (hu : ∑ j, u j ≤ d)
    (hv : ∑ j, v j ≤ d) : ∑ j, (u j + v j)/2 ≤ d := by
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.mul_over
#print axioms XuGap.GroupedPaths.Paths.triple_over
#print axioms XuGap.GroupedPaths.Paths.triple_reverse
#print axioms XuGap.GroupedPaths.reflected_block
