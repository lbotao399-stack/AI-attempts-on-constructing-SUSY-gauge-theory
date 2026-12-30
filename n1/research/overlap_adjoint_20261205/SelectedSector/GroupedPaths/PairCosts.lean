import GroupedPaths.OpenCosts

/-! Both directional sums of the continued physical pair matrix, with the individual caps for the raw, inherited and comparison lists. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

variable {Pplus J Pc Pminus P : Paths Ω α f f} {rp rm sj p : ℝ}
variable (h : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

variable {M Mc : Paths Ω α f f} {b : ℝ} (hm : M.both b) (hc : Mc.both b)

include h hm hc in
theorem ArgumentBounds.pair_total (i : ActualSlots f) :
    let A := pairPaths Pplus J Pc Pminus P M Mc
    let x := (creation Pplus J Pc).transpose.row i
    let y := (removal Pminus P).row i
    A.row i ≤ x*b*(rm+p+1) + y*b*(rp*sj+p+1) ∧
    A.transpose.row i ≤ x*b*(rm+p+1) + y*b*(rp*sj+p+1) := by
  intro A x y
  have hr := continued_block (removal Pminus P) M Mc (creation Pplus J Pc)
    (fun j : f => Sum.inl j) (mul_nonneg h.pos h.spin) h.neg hm hc h.raw.1 h.minus.2
    actualSide .raw (fun _ => rfl) i
  have hi := continued_block (removal Pminus P) M Mc (creation Pplus J Pc)
    (fun j : SignedSlot f => Sum.inr (Sum.inl j)) h.proj h.proj hm hc
    h.incoming.1.1 h.incoming.2.2 actualSide .inherited (fun _ => rfl) i
  have hq := comparison (Ω := Ω) (α := α) (f := f)
  have ht := continued_block (removal Pminus P) M Mc (creation Pplus J Pc)
    (fun j : SignedSlot f => Sum.inr (Sum.inr j)) zero_le_one zero_le_one hm hc
    hq.1.1 hq.2.2 actualSide .comparison (fun _ => rfl) i
  have eq : x*b*rm + y*b*(rp*sj) + (x*b*p + y*b*p + (x*b*1 + y*b*1)) =
      x*b*(rm+p+1) + y*b*(rp*sj+p+1) := by ring
  rw [← eq]
  constructor
  · unfold Paths.row
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact add_le_add hr.1 (add_le_add hi.1 ht.1)
  · unfold Paths.row
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact add_le_add hr.2 (add_le_add hi.2 ht.2)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ArgumentBounds.pair_total
