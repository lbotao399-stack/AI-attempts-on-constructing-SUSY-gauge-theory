import GroupedPaths.GeometricPaths

/-! Identify the series by the one-step recurrence at each entry. The inverse is proved from the defect price, without assuming a matrix inverse or a bound in a second norm. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω n : Type} {α : ℝ} [Fintype n] [DecidableEq n]
    (E : Paths Ω α n n) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) (hE : E.both q)

theorem Paths.split_remainder (ha : 0 ≤ α) (x : Ω) (k : ℕ) :
    (E.remainder hq lt hE 0).read x =
      (∑ j ∈ Finset.range k, E.read x ^ j) + (E.remainder hq lt hE k).read x := by
  ext i j
  have a := E.remainder_sum hq lt hE ha x 0 i j
  have b : HasSum (fun t : ℕ => (E.read x ^ t) i j)
      ((E.remainder hq lt hE k).read x i j + ∑ t ∈ Finset.range k, (E.read x ^ t) i j) :=
    (hasSum_nat_add_iff k).mp (E.remainder_sum hq lt hE ha x k i j)
  rw [Matrix.add_apply, Matrix.sum_apply, add_comm]
  exact a.unique b

theorem Paths.next_remainder (ha : 0 ≤ α) (x : Ω) (k : ℕ) :
    (E.remainder hq lt hE (k+1)).read x = E.read x * (E.remainder hq lt hE k).read x := by
  ext i j
  have s : HasSum (fun t : ℕ => (E.read x ^ (t+(k+1))) i j)
      ((E.read x * (E.remainder hq lt hE k).read x) i j) := by
    simp only [← Nat.add_assoc, pow_succ', Matrix.mul_apply]
    exact hasSum_sum (f := fun u t => E.read x i u * (E.read x ^ (t+k)) u j)
      (fun u _ => (E.remainder_sum hq lt hE ha x k u j).mul_left _)
  exact (E.remainder_sum hq lt hE ha x (k+1) i j).unique s

theorem Paths.neumann_right (ha : 0 ≤ α) (x : Ω) :
    (1 - E.read x) * (E.remainder hq lt hE 0).read x = 1 := by
  have a := E.split_remainder hq lt hE ha x 1
  rw [Finset.sum_range_one, pow_zero, E.next_remainder hq lt hE ha x 0] at a
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact a

theorem Paths.neumann_left (ha : 0 ≤ α) (x : Ω) :
    (E.remainder hq lt hE 0).read x * (1 - E.read x) = 1 :=
  mul_eq_one_comm.mp (E.neumann_right hq lt hE ha x)

theorem Paths.neumann_inverse (ha : 0 ≤ α) (x : Ω) :
    (E.remainder hq lt hE 0).read x = (1 - E.read x)⁻¹ :=
  (Matrix.inv_eq_right_inv (E.neumann_right hq lt hE ha x)).symm

theorem Paths.neumann_tail (ha : 0 ≤ α) (x : Ω) (k : ℕ) :
    (1 - E.read x)⁻¹ - ∑ j ∈ Finset.range (k+1), E.read x ^ j =
      (E.remainder hq lt hE (k+1)).read x := by
  rw [← E.neumann_inverse hq lt hE ha x, E.split_remainder hq lt hE ha x (k+1),
    add_sub_cancel_left]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.split_remainder
#print axioms XuGap.GroupedPaths.Paths.next_remainder
#print axioms XuGap.GroupedPaths.Paths.neumann_right
#print axioms XuGap.GroupedPaths.Paths.neumann_left
#print axioms XuGap.GroupedPaths.Paths.neumann_inverse
#print axioms XuGap.GroupedPaths.Paths.neumann_tail
