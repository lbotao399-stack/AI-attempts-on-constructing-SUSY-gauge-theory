import SignedRows.SquarePaths
import GroupedPaths.PhysicalWord

/-! Bound both physical argument maps including the actual raw creation transpose, inherited projection and the two unit comparison slots. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω F G : Type} {α : ℝ} [Fintype F] [DecidableEq F]
  {Pplus J Pc Pminus P M Mc : Paths Ω α F F} {rp rm sj p b : ℝ}
  (d : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

include d in
theorem argument_sums :
    (creation Pplus J Pc).both (rp*sj+(p+1)) ∧ (removal Pminus P).both (rm+(p+1)) := by
  have k := comparison (Ω := Ω) (α := α) (f := F)
  exact ⟨Paths.cols_both (mul_nonneg d.pos d.spin) (add_nonneg d.proj zero_le_one)
          d.raw (Paths.cols_both d.proj zero_le_one d.incoming.1 k.1),
    Paths.rows_both d.neg (add_nonneg d.proj zero_le_one)
      d.minus (Paths.rows_both d.proj zero_le_one d.incoming.2 k.2)⟩

theorem antisymmetric_cost {I : Type} [Fintype I] (side : I → ActualList)
    (A : Paths Ω α I I) (h : squareBoth A.price b) :
    squareRows (continuation side A).price (2*b) := by
  apply (h.1.add h.2).entry_le (continuation side A).nonneg
  intro i j
  rw [continuation_price, Matrix.add_apply, Matrix.transpose_apply]
  split
  · exact half_le_self (add_nonneg (A.nonneg _ _) (A.nonneg _ _))
  · exact le_add_of_nonneg_right (A.nonneg _ _)

include d in
theorem pair_squares (hm : squareBoth M.price b) (hc : squareBoth Mc.price b) :
    squareRows (pairPaths Pplus J Pc Pminus P M Mc).price
      (2*(2*((rm+(p+1))*b*(rp*sj+(p+1))))) := by
  obtain ⟨hx,hy⟩ := argument_sums d
  have x := add_nonneg (mul_nonneg d.pos d.spin) (add_nonneg d.proj zero_le_one)
  have y := add_nonneg d.neg (add_nonneg d.proj zero_le_one)
  apply antisymmetric_cost
  rw [ordered, Paths.add_price, Paths.transpose_price]
  exact (square_right x (square_left y hy hm) hx).transpose.add
    (square_right x (square_left y hy hc) hx)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.argument_sums
#print axioms XuGap.SignedRows.antisymmetric_cost
#print axioms XuGap.SignedRows.pair_squares
