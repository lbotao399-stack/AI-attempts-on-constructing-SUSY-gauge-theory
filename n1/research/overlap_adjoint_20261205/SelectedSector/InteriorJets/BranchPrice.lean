import InteriorJets.Branches

/-! One complete site tensor, including the failed raw choice. The first term vanishes at positive order for a failed remoteness test. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {T Seed J : Type} (blocked : Seed → Finset T) (g : Record T J)
    (inner rare : J → E → ℝ) (A B : J → ℝ)
    (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1) (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
    (di : ∀ j, ContDiff ℝ K (inner j)) (dr : ∀ j, ContDiff ℝ K (rare j))
    (bi : ∀ j k, k ≤ K → ‖iteratedFDeriv ℝ k (inner j) x‖ ≤ A j ^ k)
    (br : ∀ j k, k ≤ K → ‖iteratedFDeriv ℝ k (rare j) x‖ ≤ B j ^ k)

include ha hb hi hr inside di dr bi br in
theorem branch_price (k : ℕ) (hk : k ≤ K) :
    (∑ p : branches g, ‖iteratedFDeriv ℝ k (fun z => branch blocked g inner rare z p) x‖)
      ≤ (reads g A B)^k := by
  by_cases zero : k = 0
  · subst k
    simp only [norm_iteratedFDeriv_zero,pow_zero,
      Real.norm_of_nonneg (branch_nonneg blocked g inner rare x hi hr _)]
    exact (branch_total blocked g inner rare x inside).le
  by_cases rem : remote blocked g
  · have pi := profile_smooth g inner di
    have a : 0 ≤ profile g inner x :=
      (prod_unit _ (fun i => hi (g.guards.get i))).1
    have b := product_rate x (fun i => inner (g.guards.get i)) (fun i => A (g.guards.get i))
      (fun i => di (g.guards.get i)) (fun i => bi (g.guards.get i))
    have e := exits x (fun i => rare (g.guards.get i)) (fun i => B (g.guards.get i))
      (fun i => hb (g.guards.get i)) (fun i => hr (g.guards.get i))
      (fun i => dr (g.guards.get i)) (fun i => br (g.guards.get i))
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [branch,if_pos rem,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,zero_add]
    exact stop_bound x (fun z => 1-profile g inner z) (contDiff_const.sub pi)
      (complement x _ pi a b) (fun i z => telescopeAt g rare z i) (ordered_smooth g rare dr) e
      _ k hk zero (Finset.sum_nonneg fun _ _ => ha _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hb _)) (b k hk)
  · simp only [branch,if_neg rem,iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero,
      Finset.sum_const_zero]
    exact pow_nonneg (reads_nn g A B ha hb) k

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.branch_price
