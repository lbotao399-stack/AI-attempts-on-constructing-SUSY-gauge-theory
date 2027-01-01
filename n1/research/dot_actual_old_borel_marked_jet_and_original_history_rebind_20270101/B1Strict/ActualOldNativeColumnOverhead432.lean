import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! Exact original Columns (10)→(8) scalar overhead. All actual steps
have L≥1, and the added exponent is eventually at most ε. The finite
earlier overhead is independent of BOTH endpoints. No per-step
constant is iterated without its original before-ratio reserve. -/
noncomputable section
open scoped BigOperators
namespace ActualOldNativeColumnOverhead432

def earlyOverhead (L δ : ℕ → ℝ) (ε : ℝ) (cut : ℕ) : ℝ :=
  ∏ i ∈ Finset.range cut, max 1 (L i ^ (δ i - ε))

theorem earlyOverhead_nonneg (L δ : ℕ → ℝ) (ε : ℝ) (cut : ℕ) :
    0 ≤ earlyOverhead L δ ε cut := by
  unfold earlyOverhead
  exact Finset.prod_nonneg (fun i _=>zero_le_one.trans (le_max_left _ _))

theorem actual_ordered_interval_overhead
    (L δ : ℕ → ℝ) (base ε : ℝ) (cut : ℕ) (A : Finset ℕ)
    (hL : ∀ i, 1 ≤ L i) (hδ : ∀ i, cut ≤ i → δ i ≤ ε) :
    (∏ i ∈ A, L i ^ (base + δ i)) ≤
      (∏ i ∈ A, L i) ^ (base + ε) * earlyOverhead L δ ε cut := by
  classical
  have hpos : ∀ i, 0 < L i := fun i=>zero_lt_one.trans_le (hL i)
  have hsplit : ∀ i, L i ^ (base + δ i) =
      L i ^ (base + ε) * L i ^ (δ i - ε) := by
    intro i
    rw [← Real.rpow_add (hpos i)]
    congr 1 <;> ring
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib,Real.finsetProd_rpow A L (fun i _=>(hpos i).le)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _=>(hpos i).le)) _)
  calc
    _ ≤ ∏ i ∈ A, if i < cut then max 1 (L i ^ (δ i - ε)) else 1 := by
      apply Finset.prod_le_prod
      · intro i _
        exact Real.rpow_nonneg (hpos i).le _
      · intro i _
        split
        · exact le_max_right _ _
        · rename_i hi
          have hz : δ i - ε ≤ 0 := sub_nonpos.mpr (hδ i (Nat.le_of_not_gt hi))
          exact (Real.rpow_le_rpow_of_exponent_le (hL i) hz).trans_eq (Real.rpow_zero _)
    _ = ∏ i ∈ A.filter (fun i=>i<cut), max 1 (L i ^ (δ i - ε)) := by
      rw [Finset.prod_filter]
    _ ≤ earlyOverhead L δ ε cut := by
      unfold earlyOverhead
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _
        exact zero_le_one.trans (le_max_left _ _)
      · intro i _ _
        exact le_max_left _ _

/-- The original consecutive interval uses its actual recorded
spacing product M_{r,N}. The equality is supplied by the same NativeFlow
Track, and is kept explicit instead of choosing a fitted product. -/
theorem actual_columns8_scale_bound
    (L δ : ℕ → ℝ) (d : ℕ) (ε : ℝ) (cut r N : ℕ)
    (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hTrack : (∏ i ∈ Finset.Ico r N, L i)=a r / a N)
    (hL : ∀ i, 1 ≤ L i) (hδ : ∀ i, cut ≤ i → δ i ≤ ε) :
    (∏ i ∈ Finset.Ico r N, L i ^ ((d:ℝ)/2-4+δ i)) ≤
      (a r / a N) ^ ((d:ℝ)/2-4+ε) * earlyOverhead L δ ε cut := by
  rw [← hTrack]
  exact actual_ordered_interval_overhead L δ ((d:ℝ)/2-4) ε cut (Finset.Ico r N) hL hδ

end ActualOldNativeColumnOverhead432
#print axioms ActualOldNativeColumnOverhead432.actual_ordered_interval_overhead
#print axioms ActualOldNativeColumnOverhead432.actual_columns8_scale_bound
