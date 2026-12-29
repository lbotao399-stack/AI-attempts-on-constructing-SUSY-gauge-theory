import XuGap.Sprint13Retained

/-! Absolute costs before taking any gauge marginal.
The incidence factors may be chosen on the very same history as both rows.
Only *single*-label squared incidence costs, against the empty clover
assignment, occur on the right. -/

noncomputable section
namespace XuGap.Sprint13.History

variable {S A E J : Type*} [Ring A] [Algebra ℂ A] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [Fintype J] (H : History S A E J)

theorem P_nonneg (h : H.Retained) (u : Row S) : 0 ≤ H.P u :=
  Finset.sum_nonneg fun i _ => h.one_nonneg u i

theorem P₀_nonneg (h : H.Retained) : 0 ≤ H.P₀ :=
  Finset.sum_nonneg fun i _ => h.empty_nonneg i

theorem no_clover (h : H.Retained) (j : J) : ‖H.out j 1‖ ≤ H.P₀ := by
  apply le_of_sq_le_sq _ (H.P₀_nonneg h)
  calc
    _ ≤ ∑ i, ‖H.out i 1‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖H.out i 1‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    _ = _ := h.zero_rows
    _ ≤ _ := by
      rw [sq]
      exact H.convolution _ _ h.empty_nonneg h.empty_nonneg

theorem one_clover (h : H.Retained) (j : J) (y : Row S) :
    ‖H.out j (H.L.X y)‖ ^ 2 ≤ 2 * H.P y * H.P₀ := by
  calc
    _ ≤ ‖H.out j (H.L.X y)‖ ^ 2 + ‖H.out j (H.L.X (K y))‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ∑ i, (‖H.out i (H.L.X y)‖ ^ 2 + ‖H.out i (H.L.X (K y))‖ ^ 2) :=
      Finset.single_le_sum
        (f := fun i => ‖H.out i (H.L.X y)‖ ^ 2 + ‖H.out i (H.L.X (K y))‖ ^ 2)
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    _ = _ := h.one_row y
    _ ≤ H.P y * H.P₀ + H.P₀ * H.P y := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (H.convolution _ _ (h.one_nonneg y) h.empty_nonneg)
        (H.convolution _ _ h.empty_nonneg (h.one_nonneg y))
    _ = _ := by ring

/-- The square of an external incidence is charged entirely to the side
without a current. This works even if the surviving current has opposite charge. -/
theorem one_hit (h : H.Retained) (j : J) (y : Row S) (r : ℝ) :
    r * ‖H.out j (H.L.X y)‖ ≤ H.P y + r ^ 2 * H.P₀ := by
  apply le_of_sq_le_sq _ (add_nonneg (H.P_nonneg h y)
    (mul_nonneg (sq_nonneg r) (H.P₀_nonneg h)))
  rw [mul_pow]
  have he := mul_le_mul_of_nonneg_left (H.one_clover h j y) (sq_nonneg r)
  nlinarith only [he, sq_nonneg (H.P y), sq_nonneg (r ^ 2 * H.P₀)]

theorem two_hits (h : H.Retained) (j : J) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * s * ‖H.out j 1‖ ≤ (r ^ 2 * H.P₀ + s ^ 2 * H.P₀) / 2 := by
  apply (mul_le_mul_of_nonneg_left (H.no_clover h j) (mul_nonneg hr hs)).trans
  nlinarith only [mul_nonneg (sq_nonneg (r - s)) (H.P₀_nonneg h)]

/-- Keep the original two labels ordered. The two incidence entries need
not have the same output index. This is the triangle majorant before the
finite exterior identification, with one factor M per replacement. -/
def cost (j : J) (x y : Row S) (M : ℝ) (ex ey : ℂ) : ℝ :=
  ‖H.out j (H.L.X x * H.L.X y)‖ +
  M * ‖ex‖ * ‖H.out j (H.L.X y)‖ + M * ‖ey‖ * ‖H.out j (H.L.X x)‖ +
  M ^ 2 * ‖ex‖ * ‖ey‖ * ‖H.out j 1‖

def external (M : ℝ) (e : ℂ) : ℝ := (M * ‖e‖) ^ 2 * H.P₀

theorem cost_le (h : H.Retained) (j : J) (x y : Row S) (M : ℝ) (hM : 0 ≤ M) (ex ey : ℂ) :
    H.cost j x y M ex ey ≤ 2 * (H.P x + H.P y) +
      3 / 2 * (H.external M ex + H.external M ey) := by
  unfold cost external
  linarith only [H.ordered_norm h j x y,
    H.one_hit h j y (M * ‖ex‖), H.one_hit h j x (M * ‖ey‖),
    H.two_hits h j (M * ‖ex‖) (M * ‖ey‖)
      (mul_nonneg hM (norm_nonneg _)) (mul_nonneg hM (norm_nonneg _))]

end XuGap.Sprint13.History

#print axioms XuGap.Sprint13.History.P_nonneg
#print axioms XuGap.Sprint13.History.P₀_nonneg
#print axioms XuGap.Sprint13.History.no_clover
#print axioms XuGap.Sprint13.History.one_clover
#print axioms XuGap.Sprint13.History.one_hit
#print axioms XuGap.Sprint13.History.two_hits
#print axioms XuGap.Sprint13.History.cost_le
