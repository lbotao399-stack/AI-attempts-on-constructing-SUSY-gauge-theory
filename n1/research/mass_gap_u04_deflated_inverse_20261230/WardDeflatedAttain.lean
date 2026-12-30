import XuGap.WardDeflatedApproximate

/-!
# A spectral correction attaining the optimal rank cost
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def kept (v : I → ℝ) (u : Finset I) (i : I) := if i ∈ u then v i else 0

theorem kept_rank (v : I → ℝ) (u : Finset I) :
    (spec (frame A) (kept v u)).rank ≤ u.card := by
  classical
  let f := fun i => (kept v u i:ℂ)
  apply (Matrix.rank_mul_le_left _ _).trans
  apply (Matrix.rank_mul_le_right _ _).trans
  change (Matrix.diagonal f).rank ≤ _
  rw [Matrix.rank_diagonal,Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  by_contra hn
  exact he (by simp [f,kept,hn])

variable [Nonempty I]

theorem kept_loss (v : I → ℝ) (u : Finset I) :
    1 + energy (spec (frame A) v - spec (frame A) (kept v u)) =
      spare (fun i => v i ^ 2) u := by
  have he : Finset.univ.filter (fun i => i ∉ u) = uᶜ := by ext; simp
  rw [← spec_sub,spectral_sum,spare,← he,Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ u <;> simp [kept,hi]

theorem exact_rankCost (v : I → ℝ) (k : ℕ) :
    rankCost (spec (frame A) v) k = residual (fun i => v i ^ 2) k := by
  refine le_antisymm ?_ (correction A v k)
  obtain ⟨u,hu,he⟩ := minimize (fun i => v i ^ 2) k
  rw [← he,← kept_loss]
  exact rankCost_le _ ((kept_rank A v u).trans hu)

#print axioms XuGap.WardDeflated.kept
#print axioms XuGap.WardDeflated.kept_rank
#print axioms XuGap.WardDeflated.kept_loss
#print axioms XuGap.WardDeflated.exact_rankCost

end XuGap.WardDeflated
