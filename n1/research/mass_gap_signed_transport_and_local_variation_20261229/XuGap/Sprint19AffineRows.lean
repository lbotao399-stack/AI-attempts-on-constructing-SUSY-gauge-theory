import XuGap.Sprint19FiniteColumns

/-!
# Sufficient estimates on the actual selected affine rows

The sums below use the fixed projected rows after their channel weights.
Bounds on coefficients and offsets suffice. No smallness of a changed
hard selector is inferred from differentiability of an affine branch.
-/

noncomputable section
namespace XuGap.Sprint19.Windows

variable {I G R : Type*} [DecidableEq G] [Fintype R]
  {w : Windows I G} {A P : Rows G R} {L K : ℝ} {d f t : I → ℝ}

/-- Absolute row and column estimates for the projected affine system.
The A offset is needed only where the linear part changes. -/
structure RowControl (w : Windows I G) (A P : Rows G R)
    (L : ℝ) (d f t : I → ℝ) : Prop where
  nonneg : 0 ≤ L
  line : ∀ i, 0 ≤ d i
  shift : ∀ i, 0 ≤ f i
  size : ∀ i, 0 ≤ t i
  rowP : ∀ i r, ∑ x : w.patch i, |w.coeff P r x| ≤ L
  colA : ∀ i (x : w.patch i), ∑ r, |w.coeff A r x| ≤ L
  colP : ∀ i (x : w.patch i), ∑ r, |w.coeff P r x| ≤ L
  rowDiff : ∀ i r, ∑ x : w.patch i, |w.coeff P r x - w.coeff A r x| ≤ d i
  colDiff : ∀ i (x : w.patch i), ∑ r, |w.coeff P r x - w.coeff A r x| ≤ d i
  offsetDiff : ∀ i r (x : w.patch i), w.coeff P r x ≠ 0 → |P.f r - A.f r| ≤ f i
  offsetA : ∀ i r (x : w.patch i), w.coeff P r x ≠ w.coeff A r x → |A.f r| ≤ t i
  offsetP : ∀ i r (x : w.patch i), w.coeff P r x ≠ 0 → |P.f r| ≤ t i

namespace RowControl
variable (h : w.RowControl A P L d f t)
include h

theorem gram_change (i : I) (y : w.patch i) :
    ∑ x, |(w.gram P i - w.gram A i) x y| ≤ 2 * L * d i := by
  let U (r : R) (x : w.patch i) := w.coeff P r x
  let V (r : R) (x : w.patch i) := w.coeff A r x
  have point (x : w.patch i) : |(w.gram P i - w.gram A i) x y| ≤
      ∑ r, (|U r x| * |U r y - V r y| + |U r x - V r x| * |V r y|) := by
    simp only [Matrix.sub_apply, gram, Matrix.of_apply, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    change |U r x * U r y - V r x * V r y| ≤ _
    rw [show U r x * U r y - V r x * V r y =
      U r x * (U r y - V r y) + (U r x - V r x) * V r y by ring]
    simpa only [abs_mul] using abs_add_le (U r x * (U r y - V r y))
      ((U r x - V r x) * V r y)
  refine (Finset.sum_le_sum fun x _ => point x).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ r, (L * |U r y - V r y| + d i * |V r y|) := by
      apply Finset.sum_le_sum
      intro r _
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h.rowP i r) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (h.rowDiff i r) (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left (h.colDiff i y) h.nonneg)
        (mul_le_mul_of_nonneg_left (h.colA i y) (h.line i))).trans_eq (by ring)

theorem source_change (i : I) (x : w.patch i) :
    |w.source A i x - w.source P i x| ≤ L * f i + d i * t i := by
  unfold source
  rw [abs_sub_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r, (|w.coeff P r x| * f i + |w.coeff P r x - w.coeff A r x| * t i) := by
      apply Finset.sum_le_sum
      intro r _
      rw [show w.coeff P r x * P.f r - w.coeff A r x * A.f r =
        w.coeff P r x * (P.f r - A.f r) + (w.coeff P r x - w.coeff A r x) * A.f r by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      apply add_le_add
      · by_cases hz : w.coeff P r x = 0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left (h.offsetDiff i r x hz) (abs_nonneg _)
      · by_cases hz : w.coeff P r x = w.coeff A r x
        · simp [hz]
        exact mul_le_mul_of_nonneg_left (h.offsetA i r x hz) (abs_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h.colP i x) (h.shift i))
        (mul_le_mul_of_nonneg_right (h.colDiff i x) (h.size i))

theorem source_size (i : I) (x : w.patch i) : |w.source P i x| ≤ L * t i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.colP i x) (h.size i))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  rw [abs_mul]
  by_cases hz : w.coeff P r x = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h.offsetP i r x hz) (abs_nonneg _)

/-- Supply the finite-column comparison from original row bounds and
single-side inverse estimates. -/
theorem control (hk : 0 ≤ K)
    (ia : ∀ i, IsUnit (w.gram A i).det) (ip : ∀ i, IsUnit (w.gram P i).det)
    (ca : ∀ i, ∑ x : w.patch i, |w.col A i x| ≤ K)
    (cp : ∀ i (y : w.patch i), ∑ x, |(w.gram P i)⁻¹ x y| ≤ K) :
    w.Control A P K (fun i => 2 * L * d i) (fun i => L * f i + d i * t i) (fun i => L * t i) :=
  ⟨hk, ia, ip, ca, cp, h.gram_change, h.source_change, h.source_size⟩

end RowControl
end XuGap.Sprint19.Windows

#print axioms XuGap.Sprint19.Windows.RowControl.gram_change
#print axioms XuGap.Sprint19.Windows.RowControl.source_change
#print axioms XuGap.Sprint19.Windows.RowControl.source_size
#print axioms XuGap.Sprint19.Windows.RowControl.control
