import VisibleFlow.Rebuild
import LevelFlow.Computed

/-! The two tests can use different extensions of the same readings. Each matrix block, pivot threshold and matching solution is unchanged. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}

open LevelFlow

theorem build_same (B : Family V X) (t : ℕ) :
    (period T).build B t = T.build B t := by
  induction t with
  | zero => rfl
  | succ k h =>
    rw [Tests.build,Tests.build,h]
    rfl

theorem works_same (B : Family V X) (t : ℕ) :
    (period T).works B t ↔ T.works B t := by
  unfold Tests.works
  simp only [build_same]
  rfl

theorem Agree.lead (h : Agree T d d B C) (p : 0 < t) (u : t ≤ d) :
    mainBlock T B t = mainBlock (period T) C t := by
  rw [mainBlock,mainBlock,build_same]
  have w : t-1 ≤ d := by omega
  have b : Entries T d (T.build B (t-1)) (T.build C (t-1)) false t := by
    intro i
    exact ((h.truncate w).build w) _ (valid i).1 (by have := reduced i; omega)
  exact b.pivot p u (h _ p u)

theorem Agree.rest (h : Agree T d d B C) (p : 0 < t) (u : t ≤ d) :
    restBlock T B t = restBlock (period T) C t := by
  rw [restBlock,restBlock,build_same]
  have w : t-1 ≤ d := by omega
  have b : Entries T d (T.build B (t-1)) (T.build C (t-1)) false t := by
    intro i
    exact ((h.truncate w).build w) _ (valid i).1 (by have := reduced i; omega)
  exact b.blocks u (h _ p u)

end VisibleFlow

#print axioms VisibleFlow.build_same
#print axioms VisibleFlow.works_same
#print axioms VisibleFlow.Agree.lead
#print axioms VisibleFlow.Agree.rest
