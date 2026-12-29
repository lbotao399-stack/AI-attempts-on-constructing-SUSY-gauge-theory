import XuGap.ActualStationaryCompleteHistoryCtor948
import XuGap.ActualStationaryCOpPretransport948

/-! Actual terminal native COp source registered to the literal
canonical rooted history: same sites, same countable labels, same
pretransport coefficient/radius cost. This discharges the terminal
block mass bound from the canonical original history. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteTerminalRegister948
open scoped BigOperators Matrix
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryCompleteRosterHistory948 XuGap.ActualStationaryCompleteCanonicalMass948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteHistoryCtor948

variable {n:ℕ} [NeZero n] {Λ:Type*} {k:ℕ} {a:ℝ}
local notation "Blocks" => Site n → Site n → Λ → COp

def blockCost (F:Blocks) (r:Site n→Site n→Λ→ℕ) (a:ℝ) (x y:Site n) (l:Λ) :=
  ‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))

structure Registration (R:RootedRoster k a) (F:Blocks) (r:Site n→Site n→Λ→ℕ) where
  sites : Site n ≃ R.X
  labels : Λ ≃ R.L
  same : ∀ x y l,blockCost F r a x y l=cost R.F R.d R.ρ a (sites x) (sites y) (labels l)

theorem Registration.actual_terminal_budget {R:RootedRoster k a}
    {F:Blocks} {r:Site n→Site n→Λ→ℕ} (P:Registration R F r) :
    (∀ x y,Summable (blockCost F r a x y)) ∧
    (∀ x,∑ y,∑' l,blockCost F r a x y l≤R.mass) ∧
    (∀ y,∑ x,∑' l,blockCost F r a x y l≤R.mass) := by
  letI:=R.finite
  letI:=R.nonempty
  have hr:=actual_mass_budget R.F R.d R.ρ a R.hsum
  have eq (x y:Site n) : (∑' l,blockCost F r a x y l)=
      ∑' l,cost R.F R.d R.ρ a (P.sites x) (P.sites y) l := by
    calc
      _=∑' l,cost R.F R.d R.ρ a (P.sites x) (P.sites y) (P.labels l):=tsum_congr (P.same x y)
      _=_:=P.labels.tsum_eq _
  refine ⟨?_,?_,?_⟩
  · intro x y
    have h:= (P.labels.summable_iff).mpr (R.hsum (P.sites x) (P.sites y))
    exact h.congr (fun l=>(P.same x y l).symm)
  · intro x
    simp_rw [eq]
    calc
      _ = ∑ y:R.X,∑' l,cost R.F R.d R.ρ a (P.sites x) y l := by
        exact Fintype.sum_equiv P.sites _ _ (fun _=>rfl)
      _ ≤ R.mass := hr.2.1 _
  · intro y
    simp_rw [eq]
    calc
      _ = ∑ x:R.X,∑' l,cost R.F R.d R.ρ a x (P.sites y) l := by
        exact Fintype.sum_equiv P.sites _ _ (fun _=>rfl)
      _ ≤ R.mass := hr.2.2 _

end XuGap.ActualStationaryCompleteTerminalRegister948
end

#print axioms XuGap.ActualStationaryCompleteTerminalRegister948.Registration.actual_terminal_budget
