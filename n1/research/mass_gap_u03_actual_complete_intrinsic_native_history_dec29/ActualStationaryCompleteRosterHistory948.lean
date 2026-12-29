import XuGap.ActualStationaryCompleteCanonicalMass948

/-! Canonical countable physical roster at each actual finite-site
history level, retaining the original root distance and label set.
A step must supply literal reindexing of inherited and generated
rows, not a separate sequence of fitted majorants. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRosterHistory948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteCanonicalMass948
open XuGap.ActualStationaryCompleteFamilyAdd948 XuGap.ActualStationaryCountableMarkedRow948
open XuGap.ActualStationaryCompleteRadius948 XuGap.NativeStationaryInheritanceWeight947

structure RootedRoster (k:ℕ) (a:ℝ) where
  X : Type
  M : Type
  L : Type
  finite : Fintype X
  nonempty : Nonempty X
  F : Family X M L k
  d : X → X → ℝ
  d_nonneg : ∀ x y,0≤d x y
  ρ : X→M→ℝ
  ρ_nonneg : ∀ x m,0≤ρ x m
  hsum : ∀ x y,Summable (cost F d ρ a x y)

def RootedRoster.mass {k:ℕ} {a:ℝ} (r:RootedRoster k a):ℝ :=
  letI:=r.finite; letI:=r.nonempty
  actualMass r.F r.d r.ρ a

theorem RootedRoster.mass_nonneg {k:ℕ} {a:ℝ} (r:RootedRoster k a):0≤r.mass := by
  letI:=r.finite
  letI:=r.nonempty
  have h:=actual_mass_budget r.F r.d r.ρ a r.hsum
  let x:r.X:=Classical.choice r.nonempty
  have hrow : 0≤∑ y:r.X,∑' l,cost r.F r.d r.ρ a x y l:=by
    exact Finset.sum_nonneg (fun y _=>tsum_nonneg (fun l=>
      mul_nonneg (rootedWeight_nonneg _ _ (completeRadius_nonneg r.d r.ρ r.d_nonneg r.ρ_nonneg _ _ _)) (norm_nonneg _)))
  exact hrow.trans (h.2.1 x)

structure RosterUpdate {k:ℕ} {a:ℝ} (prev out:RootedRoster k a) (C q:ℝ) where
  Lgen : Type
  Linh : Type
  G : Family out.X out.M Lgen k
  I : Family out.X out.M Linh k
  labels : out.L ≃ Lgen⊕Linh
  registeredCost : ∀ x y l,cost out.F out.d out.ρ a x y l=cost (addFamily G I) out.d out.ρ a x y (labels l)
  hGen : letI:=out.finite; budget G out.d out.ρ a C
  hInh : letI:=out.finite; budget I out.d out.ρ a (q*prev.mass)

theorem RosterUpdate.actual_mass_step {k:ℕ} {a:ℝ} {prev out:RootedRoster k a}
    {C q:ℝ} (S:RosterUpdate prev out C q) (hq:q≤1/2) :
    out.mass≤C+prev.mass/2 := by
  letI:=out.finite
  letI:=out.nonempty
  have h := actual_budget_step S.G S.I out.d out.ρ a C prev.mass q prev.mass_nonneg hq S.hGen S.hInh
  have he (x y:out.X): (∑' l,cost out.F out.d out.ρ a x y l)=
      ∑' l,cost (addFamily S.G S.I) out.d out.ρ a x y l := by
    calc
      _=∑' l,cost (addFamily S.G S.I) out.d out.ρ a x y (S.labels l):=
        tsum_congr (fun l=>S.registeredCost x y l)
      _=_:=S.labels.tsum_eq _
  apply mass_le_of_budget out.F out.d out.ρ a
  refine ⟨out.hsum,?_,?_⟩
  · intro x
    simp_rw [he]
    exact h.2.1 x
  · intro y
    simp_rw [he]
    exact h.2.2 y

end XuGap.ActualStationaryCompleteRosterHistory948
end

#print axioms XuGap.ActualStationaryCompleteRosterHistory948.RootedRoster.mass_nonneg
#print axioms XuGap.ActualStationaryCompleteRosterHistory948.RosterUpdate.actual_mass_step
