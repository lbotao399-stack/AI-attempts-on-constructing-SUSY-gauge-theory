import PhysicalWindows.Parents
import WindowJets.Anchors

/-! Pay the complete frozen offset, including all copied coefficients, using the actual exponential row sum. The estimate has no factor counting frozen links. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open Sprint19 ActualFiniteSU2OverlapU01 WindowJets WickJets
variable {n : ℕ} {K : ℕ} {X F E : Type} [Fintype F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {V : E → Rows (Coordinate n) F}
    {d : Coordinate n → Coordinate n → ℝ} {a : F → Coordinate n}
    {J : F → Coordinate n → ℝ} {r t D L H N T C : ℝ}
    {fixed : Finset (Link n)} {q : E → Coordinate n → ℝ}

theorem frozen_product (h : RowsAt K u t D V J T) (b : Prices d r a J H N)
    (g : Geometry d) (hr : 0 ≤ r)
    (hl : 0 ≤ L) (hc : 0 ≤ C)
    (v : ∀ z ∈ activeSet fixed, priced K u L (t*C) (fun w => q w z)) (j : F) :
    priced K u (D+L) (t*(H*C)) (fun w =>
      ∑ z ∈ activeSet fixed, (V w).L j z * q w z) := by
  have p (z : activeSet fixed) :
      priced K u (D+L) (t*(J j z.val*C)) (fun w => (V w).L j z.val * q w z.val) := by
    rw [mul_left_comm]
    exact KernelJets.multiply (h.linear j z.val).plain (v z.val z.property)
  simp_rw [← Finset.sum_coe_sort (activeSet fixed)]
  refine WindowJets.finite _ p h.ht (add_nonneg h.hd hl)
    (fun z => mul_nonneg (b.nn j z.val) hc) ?_
  rw [← Finset.sum_mul,Finset.sum_coe_sort _ (J j)]
  refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun z _ _ => b.nn j z)).trans ?_) hc
  exact (Finset.sum_le_sum (fun z _ =>
    le_mul_of_one_le_right (b.nn j z) (Real.one_le_exp (mul_nonneg hr (g.nn (a j) z))))).trans
      (b.row j)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.frozen_product
