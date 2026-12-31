import InteriorJets.BranchPrice

/-! Sum over every tensor choice and every component of the actual unsplit array before estimating the differentiated reading. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {T Seed J : Type} (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    (inner rare : J → E → ℝ) (A B : J → ℝ)
    (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1) (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
    (di : ∀ j, ContDiff ℝ K (inner j)) (dr : ∀ j, ContDiff ℝ K (rare j))
    (bi : ∀ j k, k ≤ K → ‖iteratedFDeriv ℝ k (inner j) x‖ ≤ A j ^ k)
    (br : ∀ j k, k ≤ K → ‖iteratedFDeriv ℝ k (rare j) x‖ ≤ B j ^ k)

include di dr in
theorem weight_smooth (p : picks g) :
    ContDiff ℝ K (fun z => weight blocked g inner rare z p) :=
  contDiff_prod fun i _ => branch_smooth blocked (g i) inner rare di dr (p i)

include ha hb hi hr inside di dr bi br in
theorem picks_price (k : ℕ) (hk : k ≤ K) :
    (∑ p : picks g, ‖iteratedFDeriv ℝ k (fun z => weight blocked g inner rare z p) x‖)
      ≤ (∑ i, reads (g i) A B)^k :=
  products x (fun i p z => branch blocked (g i) inner rare z p) _
    (fun i => branch_smooth blocked (g i) inner rare di dr)
    (fun i => branch_price x blocked (g i) inner rare A B ha hb hi hr inside di dr bi br) k hk

variable {Y M : Type} [Fintype Y] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Y → E → M) {C P : ℝ}
    (df : ∀ y, ContDiff ℝ K (f y))
    (price : ∀ k ≤ K, ∑ y, ‖iteratedFDeriv ℝ k (f y) x‖ ≤ C^k * P)

include ha hb hi hr inside di dr bi br df price in
theorem parts_price (k : ℕ) (hk : k ≤ K) :
    (∑ p : picks g, ∑ y, ‖iteratedFDeriv ℝ k
      (fun z => part blocked g inner rare z (f y z) p) x‖) ≤
      ((∑ i, reads (g i) A B) + C)^k * P :=
  combine x (fun p z => weight blocked g inner rare z p) f
    (weight_smooth blocked g inner rare di dr) df
    (picks_price x blocked g inner rare A B ha hb hi hr inside di dr bi br) price k hk

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.weight_smooth
#print axioms XuGap.InteriorJets.picks_price
#print axioms XuGap.InteriorJets.parts_price
