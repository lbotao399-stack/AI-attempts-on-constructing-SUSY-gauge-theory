import GroupedPaths.RowCosts

/-! Disjoint summation of a family of two-sided matrix expansions. The outer index is retained even when the coefficients cancel after field evaluation. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ}

variable {I : Type} [Fintype m] [Fintype n] (F : I → Paths Ω α m n)
    {v : I → ℝ} (hv : Summable v) (h : ∀ k, (F k).both (v k))

include hv h in
theorem Paths.series_summable (i : m) (j : n) : Summable (fun k => (F k).price i j) :=
  Summable.of_nonneg_of_le (fun k => (F k).nonneg i j)
    (fun k => ((F k).row_single i j).trans ((h k).1 i)) hv

def Paths.series (hv : Summable v) (h : ∀ k, (F k).both (v k)) : Paths Ω α m n :=
  ⟨fun i j => Entry.collect (fun k => (F k).get i j) (Paths.series_summable F hv h i j)⟩

theorem Paths.series_price (i : m) (j : n) :
    (Paths.series F hv h).price i j = ∑' k, (F k).price i j :=
  Entry.collect_total _ (Paths.series_summable F hv h i j)

theorem Paths.series_read (ha : 0 ≤ α) (x : Ω) (i : m) (j : n) :
    (Paths.series F hv h).read x i j = ∑' k, (F k).read x i j :=
  Entry.collect_read _ (Paths.series_summable F hv h i j) ha x

include hv h in
theorem Paths.series_signed (ha : 0 ≤ α) (x : Ω) (i : m) (j : n) :
    Summable (fun k => (F k).read x i j) :=
  Summable.of_norm_bounded (Paths.series_summable F hv h i j)
    (fun k => (F k).dominated ha x i j)

theorem Paths.series_cap : (Paths.series F hv h).cap (∑' k, v k) := by
  intro i
  simp only [Paths.row, Paths.series_price]
  rw [← Summable.tsum_finsetSum (f := fun j k => (F k).price i j)
    (fun j _ => Paths.series_summable F hv h i j)]
  exact Summable.tsum_le_tsum (fun k => (h k).1 i)
    (summable_sum fun j _ => Paths.series_summable F hv h i j) hv

theorem Paths.series_both : (Paths.series F hv h).both (∑' k, v k) := by
  refine ⟨Paths.series_cap F hv h, ?_⟩
  intro j
  simp only [Paths.row, Paths.transpose_price, Matrix.transpose_apply, Paths.series_price]
  rw [← Summable.tsum_finsetSum (f := fun i k => (F k).price i j)
    (fun i _ => Paths.series_summable F hv h i j)]
  exact Summable.tsum_le_tsum (fun k => (h k).2 j)
    (summable_sum fun i _ => Paths.series_summable F hv h i j) hv

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.series_summable
#print axioms XuGap.GroupedPaths.Paths.series
#print axioms XuGap.GroupedPaths.Paths.series_price
#print axioms XuGap.GroupedPaths.Paths.series_read
#print axioms XuGap.GroupedPaths.Paths.series_signed
#print axioms XuGap.GroupedPaths.Paths.series_cap
#print axioms XuGap.GroupedPaths.Paths.series_both
