import InteriorJets.InteriorPrice
import Guarded.Selections

/-! The smoothness statement is made on held coordinates. The recorded obstruction decision stays fixed. -/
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

include di in
theorem profile_smooth : ContDiff ℝ K (profile g inner) :=
  contDiff_prod fun i _ => di (g.guards.get i)

include dr in
theorem ordered_smooth (i : Fin g.guards.length) :
    ContDiff ℝ K (fun z => telescopeAt g rare z i) :=
  exit_smooth (fun j => rare (g.guards.get j)) (fun j => dr (g.guards.get j)) i

include di dr in
theorem branch_smooth (p : branches g) :
    ContDiff ℝ K (fun z => branch blocked g inner rare z p) := by
  by_cases rem : remote blocked g
  · rcases p with _|(_|i) <;> simp only [branch,if_pos rem]
    · exact contDiff_const
    · exact profile_smooth g inner di
    · exact (contDiff_const.sub (profile_smooth g inner di)).mul (ordered_smooth g rare dr i)
  · simp only [branch,if_neg rem]
    exact contDiff_const

def reads := 2 * (∑ i, A (g.guards.get i)) + 2 * (∑ i, B (g.guards.get i))

include ha hb in
theorem reads_nn : 0 ≤ reads g A B :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ha _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hb _))

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.profile_smooth
#print axioms XuGap.InteriorJets.ordered_smooth
#print axioms XuGap.InteriorJets.branch_smooth
#print axioms XuGap.InteriorJets.reads
#print axioms XuGap.InteriorJets.reads_nn
