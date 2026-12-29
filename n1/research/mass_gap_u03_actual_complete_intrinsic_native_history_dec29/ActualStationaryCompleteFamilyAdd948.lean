import XuGap.ActualStationaryCompleteFamilyBudget948
import XuGap.ActualStationaryGeneratedRosterAdd948

/-! The actual stationary update at fixed curvature order appends
inherited and newly generated rosters on disjoint labels. Budget
addition uses their exact pretransport costs; no cancellation or
chosen new bound is counted as a physical coefficient. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteFamilyAdd948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompleteFamilyBudget948
variable {X M L R:Type*} [Fintype X]

theorem add_budget {k:ℕ} (A:Family X M L k) (B:Family X M R k)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (a C D:ℝ) (ha:budget A d ρ a C) (hb:budget B d ρ a D) :
    budget (addFamily A B) d ρ a (C+D) := by
  have hs (x y:X):Summable (cost (addFamily A B) d ρ a x y) := by
    let g:=cost (addFamily A B) d ρ a x y
    have hl:Summable (g ∘ Sum.inl):=ha.1 x y
    have hr:Summable (g ∘ Sum.inr):=hb.1 x y
    exact Summable.sum g hl hr
  have he (x y:X) : (∑' t,cost (addFamily A B) d ρ a x y t)=
      (∑' l,cost A d ρ a x y l)+(∑' r,cost B d ρ a x y r) := by
    let g:=cost (addFamily A B) d ρ a x y
    have hl:Summable (g ∘ Sum.inl):=ha.1 x y
    have hr:Summable (g ∘ Sum.inr):=hb.1 x y
    exact Summable.tsum_sum hl hr
  refine ⟨hs,?_,?_⟩
  · intro x
    simp_rw [he,Finset.sum_add_distrib]
    exact add_le_add (ha.2.1 x) (hb.2.1 x)
  · intro y
    simp_rw [he,Finset.sum_add_distrib]
    exact add_le_add (ha.2.2 y) (hb.2.2 y)

/-- Original powers after fixed L are selected: generated budget
plus one half inherited prior budget, on the same actual row. -/
theorem actual_budget_step {k:ℕ} (A:Family X M L k) (B:Family X M R k)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (a C D q:ℝ)
    (hD:0≤D) (hq:q≤1/2)
    (ha:budget A d ρ a C) (hb:budget B d ρ a (q*D)) :
    budget (addFamily A B) d ρ a (C+D/2) := by
  have h:=add_budget A B d ρ a C (q*D) ha hb
  have he:C+q*D≤C+D/2:=by nlinarith
  exact ⟨h.1,fun x=>(h.2.1 x).trans he,fun y=>(h.2.2 y).trans he⟩

end XuGap.ActualStationaryCompleteFamilyAdd948
end

#print axioms XuGap.ActualStationaryCompleteFamilyAdd948.add_budget
#print axioms XuGap.ActualStationaryCompleteFamilyAdd948.actual_budget_step
