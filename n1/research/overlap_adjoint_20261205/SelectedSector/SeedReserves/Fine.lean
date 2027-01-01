import SeedReserves.Floor

/-! A fine scalar pays separately for its typed test, the large-input term of (10.14) and the very large input used by affected anchors. Only the surviving quarter of the true clipped linear row is spent. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualOwnerFineAbsorption851
  ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d : ℝ}
variable (h : Floor X f W c a b d)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
include h in
theorem direct {v : ℝ} (hv : f*X.t ≤ v) :
    3*c*X.t^2 ≤ X.cd*v^2/4 := by
  have e := pow_le_pow_left₀ (mul_pos h.fine h.time).le hv 2
  linarith only [mul_le_mul_of_nonneg_right h.fineSeed (sq_nonneg X.t),
    mul_le_mul_of_nonneg_left e h.direct]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
include h in
theorem linear {v : ℝ} (hv : X.t < v) :
    (if f*X.t ≤ v then 3*c*X.t^2 else 0) + b*X.t*v +
      (if u < v then a*X.t*u else 0) ≤ X.bf*X.t/4*v := by
  have ht := h.time
  have hv' := ht.trans hv
  have hx : (if f*X.t ≤ v then 3*c*X.t^2 else 0) ≤ X.bf/16*X.t*v := by
    have hn := h.linear
    split
    · exact (mul_le_mul_of_nonneg_right h.strongSeed (sq_nonneg _)).trans
        (by rw [sq,← mul_assoc]; gcongr)
    positivity
  have he : (if u < v then a*X.t*u else 0) ≤ X.bf/16*X.t*v := by
    have hn := h.linear
    split
    · next g =>
      refine (mul_le_mul_of_nonneg_left g.le (mul_pos h.very ht).le).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.fineExtra ht.le) hv'.le
    positivity
  have hy := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.finePay ht.le) hv'.le
  linarith only [hx,he,hy,show 0 ≤ X.bf*X.t*v by have := h.linear; positivity]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero m] in
include h in
theorem fine (hs : X.t ≤ u) (p : F) :
    (if f*X.t ≤ chord (X.fineGroup p) then 3*c*X.t^2 else 0) +
      (if X.t < chord (X.fineGroup p) then b*X.t*chord (X.fineGroup p) else 0) +
      (if u < chord (X.fineGroup p) then a*X.t*u else 0) ≤
    weakSeedReserve X f p + (if X.t < chord (X.fineGroup p) then
      X.bf*X.t/4*chord (X.fineGroup p) else 0) := by
  unfold weakSeedReserve
  by_cases hx : chord (X.fineGroup p) ≤ X.t
  · simp only [if_neg hx.not_gt,if_neg (hx.trans hs).not_gt,if_pos hx,add_zero]
    split
    · exact direct X h (by assumption)
    exact le_rfl
  simp only [if_neg hx,if_pos (lt_of_not_ge hx),zero_add]
  exact linear X h (lt_of_not_ge hx)

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.direct
#print axioms XuGap.SeedReserves.linear
#print axioms XuGap.SeedReserves.fine
