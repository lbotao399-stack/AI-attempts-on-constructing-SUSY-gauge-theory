import OccupiedCover.Spare

/-! Price each exterior coefficient by its own supremum over the full chart. One ambient path envelope controls every such choice without a common maximizing configuration. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {Ω K Y I : Type} {α s q h B R η : ℝ} {d : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a n L : ℕ} [NeZero n] [NeZero L] (root : I → Site (L*n)) (old : I → Finset (Site (L*n))) (c : Ω → I → ℂ)
variable {U : Ω → ActualFiniteSU2OverlapU01.Config (L*n)}
    {X : K → ActualFiniteSU2OverlapU01.Site (L*n)} {Z : Y → ActualFiniteSU2OverlapU01.Site (L*n)}
    {D : ∀ t : labels A C key k h, Fin (d t.1) → chains (L*n)}

def worst (t : labels A C key k h) :=
  spare A C key k t * ∑ y : Finset Y, ⨆ x, ‖item A C key k c t y x‖

omit [Fintype K] in
theorem worst_nn (t : labels A C key k h) : 0 ≤ worst A C key k c t :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg (fun _ => norm_nonneg _))

theorem worst_price (ha : 0 ≤ α) (hh : 0 < h) (op : A.cap s) (sq : squareRows C.price q)
    (r : recorded A C key k U X Z a h 1 D) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ x i, ‖c x i‖ ≤ w i) (t : labels A C key k h) :
    Real.exp (span (fun t => old t.1) D a t) * worst A C key k c t ≤
      Real.exp (coverNumber a (old t.1)) * w t.1 * raw A C key k t := by
  have he : Real.exp (span (fun t => old t.1) D a t) * spare A C key k t =
      Real.exp (coverNumber a (old t.1)) * expense 1 (D t) t.2.val := by
    simp only [span,spare,expense,Nat.cast_add,Nat.cast_sum,one_mul,← Real.exp_add,add_assoc]
  rw [worst,← mul_assoc,he,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right (recorded.cost _ _ _ _ r t)
    (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg (fun _ => norm_nonneg _))) ?_
  have pos := zero_le_one.trans (itemWeight_ge A C key k ha zero_le_one t)
  rw [Finset.mul_sum,raw,paidCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Real.mul_iSup_of_nonneg pos]
  apply Real.iSup_le _ (mul_nonneg (hw _) (envelope_nonneg _ _ _ ha zero_le_one _ _ _))
  intro x
  rw [item,norm_mul,mul_left_comm]
  refine (mul_le_mul_of_nonneg_right (hc x t.1) (mul_nonneg pos (norm_nonneg _))).trans ?_
  exact mul_le_mul_of_nonneg_left (envelope_ge (restrictOpen A (key t.1))
    (restrictPair C (key t.1)) k ha hh zero_le_one (fun i => op (key t.1 i))
    (restrict_square C (key t.1) sq) t.2.val x y) (hw t.1)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.worst
#print axioms XuGap.OccupiedCover.worst_nn
#print axioms XuGap.OccupiedCover.worst_price
