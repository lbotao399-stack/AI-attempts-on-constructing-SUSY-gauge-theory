import SignedRows.Arguments
import SignedRows.SignedTable
import SignedRows.UniformOutput

/-! Read the actual signed open and pair tables. The nonnegative square bound is on the internal contraction on fine slots, before either argument is attached. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω F G : Type} {α : ℝ} [Fintype F] [DecidableEq F]
  {Pplus J Pc Pminus P M Mc : Paths Ω α F F} {rp rm sj p b : ℝ}
  (d : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

variable [Fintype G] {Ep : Paths Ω α G F} {Eh : Paths Ω α F G}
  {e : ℝ} (he : 0 ≤ e) (hp : Ep.transpose.cap e) (hh : Eh.cap e)
  (hm : squareBoth M.price b) (hc : squareBoth Mc.price b)
  (ha : 0 ≤ α) (x : Ω) (compP : Pc.read x = 1 - P.read x) (compM : Mc.read x = 1 - M.read x)

structure rowData {I Y : Type} [Fintype I] [Fintype Y]
    (A : Matrix I Y ℂ) (D : Matrix I I ℂ) (s q : ℝ) : Prop where
  opened : ∀ i, ∑ y, ‖A i y‖ ≤ s
  paired : ∀ i, ∑ j, ‖D i j‖^2 ≤ q^2

include d he hp hh hm hc ha compP compM in
theorem physical_rows :
    rowData
      (physicalOpen (Pplus.read x) (J.read x) (Pminus.read x) (P.read x) (Ep.read x) (Eh.read x))
      (physicalPair (Pplus.read x) (J.read x) (Pminus.read x) (P.read x) (M.read x))
      (max (rp*sj+rm) (max p 1)*e) (2*(2*((rm+(p+1))*b*(rp*sj+(p+1))))) := by
  have op : (openPaths Pplus J Pc Pminus P Ep Eh).read x =
      physicalOpen (Pplus.read x) (J.read x) (Pminus.read x) (P.read x) (Ep.read x) (Eh.read x) :=
    open_read _ _ _ _ _ _ _ ha x compP
  rw [← op, ← physical_pair_eq _ _ _ _ _ _ _ ha x compP compM]
  constructor
  · intro i
    exact (Finset.sum_le_sum fun y _ => (openPaths Pplus J Pc Pminus P Ep Eh).dominated ha x i y).trans
      (d.open_cap he hp hh i)
  · intro i
    exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      ((pairPaths Pplus J Pc Pminus P M Mc).dominated ha x i j) 2).trans (pair_squares d hm hc i)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.rowData
#print axioms XuGap.SignedRows.physical_rows
