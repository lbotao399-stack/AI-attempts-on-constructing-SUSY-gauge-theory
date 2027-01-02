import PhysicalWindows.Frozen

/-! Substitute the frozen coordinates only on selected rows, preserving the order of the subtractions and the derivative scale. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open Sprint19 ActualFiniteSU2OverlapU01 WindowJets WickJets
variable {n : ℕ} {K : ℕ} {X F E : Type} [Fintype F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {V : E → Rows (Coordinate n) F}
    {d : Coordinate n → Coordinate n → ℝ} {a : F → Coordinate n}
    {J : F → Coordinate n → ℝ} {r t D L H N T C : ℝ}
    {fixed : Finset (Link n)} {q : E → Coordinate n → ℝ}

theorem held_rows (h : RowsAt K u t D V J T) (b : Prices d r a J H N)
    (g : Geometry d) (hr : 0 ≤ r)
    (hl : 0 ≤ L) (hc : 0 ≤ C)
    (v : ∀ z ∈ activeSet fixed, priced K u L (t*C) (fun w => q w z)) :
    RowsAt K u t (D+L) (fun w => held fixed (q w) (V w)) J (T+H*C) := by
  have k := le_add_of_nonneg_right (a := D) hl
  refine ⟨h.ht,h.lt,add_nonneg h.hd hl,add_nonneg h.hf (mul_nonneg b.hr hc),
    fun i z => (h.linear i z).expand h.ht h.hd k le_rfl,fun j => ?_⟩
  rw [mul_add]
  exact KernelJets.sum_two (KernelJets.upgrade (h.offset j) h.hd k)
    (frozen_product h b g hr hl hc v j)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.held_rows
