import XuGap.ActualStationaryCanonicalMass948

/-! Canonical countable physical roster at each actual finite-site
history level, retaining the original root distance and label set.
A step must supply literal reindexing of inherited and generated
rows, not a separate sequence of fitted majorants. -/
noncomputable section
namespace XuGap.ActualStationaryCanonicalRosterHistory948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryGeneratedBudget948 XuGap.ActualStationaryCanonicalMass948
open XuGap.ActualStationaryInheritedBudgetAdd948 XuGap.ActualStationaryCountableMarkedRow948
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947

structure RootedRoster (k:ℕ) (a:ℝ) where
  X : Type
  L : Type
  finite : Fintype X
  nonempty : Nonempty X
  F : Family X X L k
  d : X → X → ℝ
  d_nonneg : ∀ x y,0≤d x y
  hsum : ∀ x y,Summable (cost F d a x y)

def RootedRoster.mass {k:ℕ} {a:ℝ} (r:RootedRoster k a):ℝ :=
  letI:=r.finite; letI:=r.nonempty
  actualMass r.F r.d a

theorem RootedRoster.mass_nonneg {k:ℕ} {a:ℝ} (r:RootedRoster k a):0≤r.mass := by
  letI:=r.finite
  letI:=r.nonempty
  have h:=actual_mass_budget r.F r.d a r.hsum
  let x:r.X:=Classical.choice r.nonempty
  have hrow : 0≤∑ y:r.X,∑' l,cost r.F r.d a x y l:=by
    exact Finset.sum_nonneg (fun y _=>tsum_nonneg (fun l=>
      mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg r.d r.d_nonneg _ _ _)) (norm_nonneg _)))
  exact hrow.trans (h.2.1 x)

structure RosterUpdate {k:ℕ} {a:ℝ} (prev out:RootedRoster k a) (C q:ℝ) where
  Lgen : Type
  Linh : Type
  G : Family out.X out.X Lgen k
  I : Family out.X out.X Linh k
  labels : out.L ≃ Lgen⊕Linh
  registeredCost : ∀ x y l,cost out.F out.d a x y l=cost (addFamily G I) out.d a x y (labels l)
  hGen : letI:=out.finite; budget G out.d a C
  hInh : letI:=out.finite; budget I out.d a (q*prev.mass)

theorem RosterUpdate.actual_mass_step {k:ℕ} {a:ℝ} {prev out:RootedRoster k a}
    {C q:ℝ} (S:RosterUpdate prev out C q) (hq:q≤1/2) :
    out.mass≤C+prev.mass/2 := by
  letI:=out.finite
  letI:=out.nonempty
  have h := actual_budget_step S.G S.I out.d a C prev.mass q prev.mass_nonneg hq S.hGen S.hInh
  have he (x y:out.X): (∑' l,cost out.F out.d a x y l)=
      ∑' l,cost (addFamily S.G S.I) out.d a x y l := by
    calc
      _=∑' l,cost (addFamily S.G S.I) out.d a x y (S.labels l):=
        tsum_congr (fun l=>S.registeredCost x y l)
      _=_:=S.labels.tsum_eq _
  apply mass_le_of_budget out.F out.d a
  refine ⟨out.hsum,?_,?_⟩
  · intro x
    simp_rw [he]
    exact h.2.1 x
  · intro y
    simp_rw [he]
    exact h.2.2 y

end XuGap.ActualStationaryCanonicalRosterHistory948
end

#print axioms XuGap.ActualStationaryCanonicalRosterHistory948.RootedRoster.mass_nonneg
#print axioms XuGap.ActualStationaryCanonicalRosterHistory948.RosterUpdate.actual_mass_step
