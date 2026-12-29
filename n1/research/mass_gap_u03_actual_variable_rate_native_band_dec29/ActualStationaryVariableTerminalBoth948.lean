import XuGap.ActualStationaryVariableTerminalRegister948
import XuGap.ActualStationaryCompleteCombinedTerminal948

/-! Same two literal physical terminal blocks, independent recovered
rates and actual masses, one common terminal minimum rate. No
invented fixed-rate history or repeated 12-dimensional flatten. -/
noncomputable section
namespace XuGap.ActualStationaryVariableTerminalBoth948
open scoped Matrix BigOperators
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteTerminalRegister948
open XuGap.ActualStationaryCompleteCombinedTerminal948
open XuGap.ActualStationaryVariableRate948 XuGap.ActualStationaryVariableTerminalRegister948
variable {n:ℕ} [NeZero n] {L R:Type*} {a1 a2:ℝ}

theorem variable_terminal_both (T1:RootedRoster 1 a1) (T2:RootedRoster 2 a2)
    (F1:Site n → Site n → L → COp) (F2:Site n → Site n → R → COp)
    (r1:Site n→Site n→L→ℕ) (r2:Site n→Site n→R→ℕ)
    (X:RateFreeRegistration T1 F1 r1) (Y:RateFreeRegistration T2 F2 r2) :
    let a:=min a1 a2
    (∀ x y,Summable (blockCost (combineF F1 F2) (combineR r1 r2) a x y)) ∧
    (∀ x,∑ y,∑' l,blockCost (combineF F1 F2) (combineR r1 r2) a x y l≤T1.mass+T2.mass) ∧
    (∀ y,∑ x,∑' l,blockCost (combineF F1 F2) (combineR r1 r2) a x y l≤T1.mass+T2.mass) := by
  let a:=min a1 a2
  obtain ⟨hS1,hr1,hc1⟩:=(X.register (min_le_left a1 a2)).actual_terminal_budget
  obtain ⟨hS2,hr2,hc2⟩:=(Y.register (min_le_right a1 a2)).actual_terminal_budget
  have hs (x y:Site n):Summable (blockCost (combineF F1 F2) (combineR r1 r2) a x y):=by
    let g:=blockCost (combineF F1 F2) (combineR r1 r2) a x y
    have hl:Summable (g ∘ Sum.inl):=hS1 x y
    have hr:Summable (g ∘ Sum.inr):=hS2 x y
    exact Summable.sum g hl hr
  have he (x y:Site n):(∑' l,blockCost (combineF F1 F2) (combineR r1 r2) a x y l)=
      (∑' l,blockCost F1 r1 a x y l)+(∑' l,blockCost F2 r2 a x y l) := by
    let g:=blockCost (combineF F1 F2) (combineR r1 r2) a x y
    have hl:Summable (g ∘ Sum.inl):=hS1 x y
    have hr:Summable (g ∘ Sum.inr):=hS2 x y
    exact Summable.tsum_sum hl hr
  refine ⟨hs,?_,?_⟩
  · intro x
    change ∑ y,∑' l,blockCost (combineF F1 F2) (combineR r1 r2) a x y l≤T1.mass+T2.mass
    simp_rw [he,Finset.sum_add_distrib]
    exact (add_le_add (hr1 x) (hr2 x)).trans (combined_minimum_rate T1 T2)
  · intro y
    change ∑ x,∑' l,blockCost (combineF F1 F2) (combineR r1 r2) a x y l≤T1.mass+T2.mass
    simp_rw [he,Finset.sum_add_distrib]
    exact (add_le_add (hc1 y) (hc2 y)).trans (combined_minimum_rate T1 T2)

end XuGap.ActualStationaryVariableTerminalBoth948
end
#print axioms XuGap.ActualStationaryVariableTerminalBoth948.variable_terminal_both
