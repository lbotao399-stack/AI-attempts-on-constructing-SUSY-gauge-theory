import OccupiedCover.OneAnchor
import RetainedPaths.ReadCosts

/-! Keep the quarter exponent on all individual paths. The complete cover and each true exterior output use the same label and field. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {Ω K Y I : Type} {α s q h B R η : ℝ} {d : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a n L : ℕ} [NeZero n] [NeZero L] (root : I → Site (L*n)) (old : I → Finset (Site (L*n))) (c : Ω → I → ℂ)

def spare (t : labels A C key k h) :=
  Real.exp (∑ j, remainder (restrictOpen A (key t.1)) (restrictPair C (key t.1)) k (t.2.val j))

def value (t : labels A C key k h) (x : Ω) :=
  spare A C key k t * ∑ y, ‖item A C key k c t y x‖

omit [Fintype K] in
theorem value_nn (t : labels A C key k h) (x : Ω) : 0 ≤ value A C key k c t x :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => norm_nonneg _)

variable {U : Ω → ActualFiniteSU2OverlapU01.Config (L*n)}
    {X : K → ActualFiniteSU2OverlapU01.Site (L*n)} {Z : Y → ActualFiniteSU2OverlapU01.Site (L*n)}
    {D : ∀ t : labels A C key k h, Fin (d t.1) → chains (L*n)}

theorem spare_read (ha : 0 ≤ α) (hh : 0 < h) (op : A.cap s) (sq : squareRows C.price q)
    (r : recorded A C key k U X Z a h 1 D)
    (t : labels A C key k h) (x : Ω) :
    Real.exp (span (fun t => old t.1) D a t) * value A C key k c t x ≤
      Real.exp (coverNumber a (old t.1)) * ‖c x t.1‖ * raw A C key k t := by
  have he : Real.exp (span (fun t => old t.1) D a t) * spare A C key k t =
      Real.exp (coverNumber a (old t.1)) * expense 1 (D t) t.2.val := by
    simp only [span,spare,expense,Nat.cast_add,Nat.cast_sum,one_mul,← Real.exp_add,add_assoc]
  rw [value,← mul_assoc,he,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right (recorded.cost _ _ _ _ r t)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)) ?_
  simp only [item, norm_mul, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [← Finset.mul_sum,itemWeight,raw] using
      paidCost_ge A C (key t.1) k ha hh zero_le_one op sq t.2 (fun _ => x)) (norm_nonneg _)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.spare
#print axioms XuGap.OccupiedCover.value
#print axioms XuGap.OccupiedCover.value_nn
#print axioms XuGap.OccupiedCover.spare_read
