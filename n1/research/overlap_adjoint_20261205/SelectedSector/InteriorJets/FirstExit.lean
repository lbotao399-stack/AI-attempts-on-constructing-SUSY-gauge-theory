import InteriorJets.Split
import Guarded.Profiles

/-! Peel the first rare guard in list order. The tail retains its own order and the same argument. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
variable {n : ℕ} {E : Type} (f : Fin n → E → ℝ)

theorem first (f : Fin (n+1) → E → ℝ) :
    (fun z => share (fun i => f i z) 0) = (fun z => 1 - f 0 z) := by
  funext z
  simp [share]

theorem later (f : Fin (n+1) → E → ℝ) (i : Fin n) :
    (fun z => share (fun j => f j z) i.succ) =
    (fun z => f 0 z * share (fun j : Fin n => f j.succ z) i) := by
  funext z
  simp only [share,Finset.prod_filter,Fin.prod_univ_succ,if_pos (show 0 < i.succ from Nat.zero_lt_succ i.val),Fin.succ_lt_succ_iff]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    (df : ∀ i, ContDiff ℝ K (f i))

include df in
theorem exit_smooth (i : Fin n) :
    ContDiff ℝ K (fun z => share (fun j => f j z) i) :=
  (contDiff_const.sub (df i)).mul (contDiff_prod fun j _ => df j)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.first
#print axioms XuGap.InteriorJets.later
#print axioms XuGap.InteriorJets.exit_smooth
