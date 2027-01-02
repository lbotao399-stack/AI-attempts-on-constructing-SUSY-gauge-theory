import OccupiedCover.OneAnchor

/-! Recover an unrooted summability bound just for the signed equality. The finite lattice volume will not enter the site estimate. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {Ω K Y I : Type} {α s q h B R η : ℝ} {d : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a m : ℕ} [NeZero m] (root : I → Site m) (old : I → Finset (Site m)) (c : Ω → I → ℂ)

variable {width : ℝ}

theorem full_price (hw : 0 ≤ width) (pay : anchorPay root old c a width η d)
    (x : Ω) (v : Finset I) :
    ∑ i ∈ v, ‖c x i‖ * width^(d i) ≤ Fintype.card (Site m) * η := by
  classical
  rw [← Finset.sum_fiberwise v root]
  refine (Finset.sum_le_sum (fun u _ => (Finset.sum_le_sum (fun i _ => ?_)).trans
    (pay x u _ (fun _ h => (Finset.mem_filter.mp h).2)))).trans ?_
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _))) (pow_nonneg hw _)
  · simp

theorem width_nn (pr : 0 < R) (hs : 0 ≤ s) (hb : 0 ≤ B) (q : ℝ) :
    0 ≤ widthCost s q 1 B/R^3 := by
  have e := sub_pos.mpr (show Real.exp (-(1:ℝ)/4) < 1 from Real.exp_lt_one_iff.mpr (by norm_num))
  unfold widthCost
  positivity

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.full_price
#print axioms XuGap.OccupiedCover.width_nn
