import XuGap.WardDeflatedDifferentiate

/-!
# Exact column sampling recursion, with a no-change choice of unit weight
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

theorem counted_total (q : ℕ) :
    ∑ i, energy (column A i) * totalThrough (levels (remove A (column A i))) q =
      ∑ u : Finset I, action (q+1) u (item (levels A) u * (u.card:ℝ)) := by
  calc
    _ = ∑ i, energy (column A i) * (∑ j : Fin (Fintype.card I+1+1), weight 1 (q+1) j *
         (node 1 j * series (levels (remove A (column A i))) (node 1 j))) := by
      simp_rw [scaled_recover]
    _ = ∑ j : Fin (Fintype.card I+1+1), weight 1 (q+1) j *
          (∑ i, energy (column A i) *
            (node 1 j * series (levels (remove A (column A i))) (node 1 j))) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        mul_left_comm _ _ _
    _ = _ := by
      have hn (j : Fin (Fintype.card I+1+1)) : 0 ≤ node 1 j := by unfold node; positivity
      simp_rw [fun j => counted_series A (hn j)]
      exact probe_recover (fun u : Finset I => item (levels A) u * (u.card:ℝ))
        Finset.card (Fintype.card I+1) (q+1) fun u => (Finset.card_le_univ u).trans (Nat.le_succ _)

theorem one_step (q : ℕ) :
    totalThrough (levels A) q +
      ∑ i, energy (column A i) * totalThrough (levels (remove A (column A i))) q ≤
      totalThrough (levels A) (q+1) * ((q:ℝ)+1) := by
  rw [counted_total,totalThrough,totalThrough,← Finset.sum_add_distrib,Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => multiply_layer _ (levels_nonneg A) u q

#print axioms XuGap.WardDeflated.counted_total
#print axioms XuGap.WardDeflated.one_step

end XuGap.WardDeflated
