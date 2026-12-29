import XuGap.ActualStationaryCompleteTerminalRegister948

/-! Combined one/two-curvature complete actual terminal block roster.
Disjoint labels preserve both degree read and costs from the
canonical same history, not a second independent terminal budget. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteCombinedTerminal948
open scoped BigOperators Matrix
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryCompleteRosterHistory948 XuGap.ActualStationaryCompleteHistoryCtor948
open XuGap.ActualStationaryCompleteTerminalRegister948
open XuGap.ActualStationaryHistoryProvider948

variable {n:ℕ} [NeZero n] {Hist L R:Type*}

def combineF (F1:Site n → Site n → L → COp) (F2:Site n → Site n → R → COp)
    (x y:Site n) : L⊕R → COp := Sum.elim (F1 x y) (F2 x y)

def combineR (r1:Site n→Site n→L→ℕ) (r2:Site n→Site n→R→ℕ)
    (x y:Site n) : L⊕R → ℕ := Sum.elim (r1 x y) (r2 x y)

theorem actual_terminal_both (P:ActualHistory Hist) (h:Hist)
    (F1:Site n → Site n → L → COp) (F2:Site n → Site n → R → COp)
    (r1:Site n→Site n→L→ℕ) (r2:Site n→Site n→R→ℕ)
    (X:Registration (P.r1 h (P.depth h)) F1 r1)
    (Y:Registration (P.r2 h (P.depth h)) F2 r2) :
    (∀ x y,Summable (blockCost (combineF F1 F2) (combineR r1 r2) P.a x y)) ∧
    (∀ x,∑ y,∑' l,blockCost (combineF F1 F2) (combineR r1 r2) P.a x y l≤P.original.terminalCost h) ∧
    (∀ y,∑ x,∑' l,blockCost (combineF F1 F2) (combineR r1 r2) P.a x y l≤P.original.terminalCost h) := by
  obtain ⟨hS1,hr1,hc1⟩:=X.actual_terminal_budget
  obtain ⟨hS2,hr2,hc2⟩:=Y.actual_terminal_budget
  have hs (x y:Site n):Summable (blockCost (combineF F1 F2) (combineR r1 r2) P.a x y):=by
    let g:=blockCost (combineF F1 F2) (combineR r1 r2) P.a x y
    have hl:Summable (g ∘ Sum.inl):=hS1 x y
    have hr:Summable (g ∘ Sum.inr):=hS2 x y
    exact Summable.sum g hl hr
  have he (x y:Site n):(∑' l,blockCost (combineF F1 F2) (combineR r1 r2) P.a x y l)=
      (∑' l,blockCost F1 r1 P.a x y l)+(∑' l,blockCost F2 r2 P.a x y l) := by
    let g:=blockCost (combineF F1 F2) (combineR r1 r2) P.a x y
    have hl:Summable (g ∘ Sum.inl):=hS1 x y
    have hr:Summable (g ∘ Sum.inr):=hS2 x y
    exact Summable.tsum_sum hl hr
  refine ⟨hs,?_,?_⟩
  · intro x
    simp_rw [he,Finset.sum_add_distrib,actual_terminal_mass]
    exact add_le_add (hr1 x) (hr2 x)
  · intro y
    simp_rw [he,Finset.sum_add_distrib,actual_terminal_mass]
    exact add_le_add (hc1 y) (hc2 y)

end XuGap.ActualStationaryCompleteCombinedTerminal948
end

#print axioms XuGap.ActualStationaryCompleteCombinedTerminal948.actual_terminal_both
