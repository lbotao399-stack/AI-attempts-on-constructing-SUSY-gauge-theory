import XuGap.ActualStationaryCompleteRosterHistory948
import XuGap.ActualStationaryThreeRecovery948

/-! Original schedule rates change with index and recovery segment.
Each actual rooted coefficient roster carries its own rate. The
one-step inherited/generated update only uses previous true mass,
so no impossible uniform rate across all smoothing indices. -/
noncomputable section
namespace XuGap.ActualStationaryVariableRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteCanonicalMass948
open XuGap.ActualStationaryCompleteFamilyAdd948 XuGap.ActualStationaryCountableMarkedRow948
open XuGap.ActualStationaryCompleteRadius948 XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryCompleteRosterHistory948

structure VariableUpdate {k:ℕ} {a b:ℝ} (prev:RootedRoster k a) (out:RootedRoster k b) (C q:ℝ) where
  Lgen : Type
  Linh : Type
  G : Family out.X out.M Lgen k
  I : Family out.X out.M Linh k
  labels : out.L ≃ Lgen⊕Linh
  registeredCost : ∀ x y l,cost out.F out.d out.ρ b x y l=cost (addFamily G I) out.d out.ρ b x y (labels l)
  hGen : letI:=out.finite; budget G out.d out.ρ b C
  hInh : letI:=out.finite; budget I out.d out.ρ b (q*prev.mass)

theorem VariableUpdate.mass_step {k:ℕ} {a b:ℝ} {prev:RootedRoster k a} {out:RootedRoster k b}
    {C q:ℝ} (S:VariableUpdate prev out C q):out.mass≤C+q*prev.mass := by
  letI:=out.finite
  letI:=out.nonempty
  have h:=add_budget S.G S.I out.d out.ρ b C (q*prev.mass) S.hGen S.hInh
  have he (x y:out.X): (∑' l,cost out.F out.d out.ρ b x y l)=
      ∑' l,cost (addFamily S.G S.I) out.d out.ρ b x y l := by
    calc
      _=∑' l,cost (addFamily S.G S.I) out.d out.ρ b x y (S.labels l):=
        tsum_congr (fun l=>S.registeredCost x y l)
      _=_:=S.labels.tsum_eq _
  apply mass_le_of_budget out.F out.d out.ρ b
  refine ⟨out.hsum,?_,?_⟩
  · intro x
    simp_rw [he]
    exact h.2.1 x
  · intro y
    simp_rw [he]
    exact h.2.2 y

end XuGap.ActualStationaryVariableRoster948
end
#print axioms XuGap.ActualStationaryVariableRoster948.VariableUpdate.mass_step
