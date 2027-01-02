import SignedRows.WeightProduct

/-! A common pair of weight functions controls an infinite series entrywise and in both weighted directions. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} [Fintype I] [Fintype J] {a b : ℝ}
  {l : I → ℝ} {r : J → ℝ} {t : K → ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}

variable {E : K → Matrix I J ℝ} {v : K → ℝ} (hv : Summable v) (h : ∀ k, weighted (E k) l r (v k))

include hv h in
theorem weighted.summable (i : I) (j : J) : Summable (fun k => E k i j) :=
  Summable.of_nonneg_of_le (fun k => (h k).nn i j) (fun k => (h k).entry i j)
    (hv.mul_right (l i / r j))

include hv h in
theorem weighted.sum_row (i : I) :
    ∑ j, (∑' k, E k i j) * r j ≤ (∑' k, v k) * l i := by
  have w (j) := (weighted.summable hv h i j).mul_right (r j)
  simp only [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (f := fun j k => E k i j * r j) (fun j _ => w j)]
  exact Summable.tsum_le_tsum (fun k => (h k).row i) (summable_sum fun j _ => w j)
    (hv.mul_right _)

include hv h in
theorem weighted.series [Nonempty K] :
    weighted (fun i j => ∑' k, E k i j) l r (∑' k, v k) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact ⟨fun i j => tsum_nonneg fun w => (h w).nn i j,tsum_nonneg fun w => (h w).pos,
    (h k).lhs,(h k).rhs, weighted.sum_row hv h,
    weighted.sum_row hv (fun w => (h w).flip)⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted.summable
#print axioms XuGap.SignedRows.weighted.sum_row
#print axioms XuGap.SignedRows.weighted.series
