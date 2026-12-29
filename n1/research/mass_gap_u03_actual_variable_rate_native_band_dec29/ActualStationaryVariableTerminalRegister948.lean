import XuGap.ActualStationaryVariableRate948
import XuGap.ActualStationaryCompleteTerminalRegister948

/-! Original complete radius and pretransport coefficient norm
registration before choosing a terminal analytic rate. This pays
the common minimum rate without re-fitting the actual physical
terminal history. -/
noncomputable section
namespace XuGap.ActualStationaryVariableTerminalRegister948
open scoped Matrix BigOperators
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryCompleteRosterHistory948 XuGap.ActualStationaryCompleteTerminalRegister948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteRadius948
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryVariableRate948
variable {n:ℕ} [NeZero n] {Λ:Type*} {k:ℕ} {a b:ℝ}
local notation "Blocks" => Site n → Site n → Λ → COp

structure RateFreeRegistration (T:RootedRoster k b) (F:Blocks) (r:Site n→Site n→Λ→ℕ) where
  sites:Site n≃T.X
  labels:Λ≃T.L
  sameNorm:∀ x y l,‖F x y l‖=‖T.F.coefficient (sites x) (sites y) (labels l)‖
  sameRadius:∀ x y l,(r x y l:ℝ)=completeRadius T.d T.ρ (sites x) (sites y)
    (T.F.marks (sites x) (sites y) (labels l))

def RateFreeRegistration.register {T:RootedRoster k b} {F:Blocks} {r:Site n→Site n→Λ→ℕ}
    (Q:RateFreeRegistration T F r) (hab:a≤b):Registration (rateRestrict T hab) F r where
  sites:=Q.sites
  labels:=Q.labels
  same:=by
    intro x y l
    unfold blockCost cost rootedWeight
    change ‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))=
      (1+completeRadius T.d T.ρ (Q.sites x) (Q.sites y) (T.F.marks _ _ _))*
        Real.exp (a*completeRadius T.d T.ρ (Q.sites x) (Q.sites y) (T.F.marks _ _ _))*‖T.F.coefficient _ _ _‖
    rw [Q.sameNorm,Q.sameRadius]
    ac_rfl

end XuGap.ActualStationaryVariableTerminalRegister948
end
#print axioms XuGap.ActualStationaryVariableTerminalRegister948.RateFreeRegistration.register
