import XuGap.ActualStationaryReflectedTerminalReg948
import XuGap.ActualStationaryCompleteTerminalRegister948

/-! Original pretransport physical COp radius and root cost
registration transfer to exact native block packet. The source
physical norm mass is unchanged before the old once-only flatten. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedBlockCost948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryReflectedTerminalReg948
open XuGap.ActualStationaryCompleteRosterHistory948 XuGap.ActualStationaryCompleteCanonicalMass948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteTerminalRegister948
variable {n:ℕ} [NeZero n] {Λ:Type*} {k:ℕ} {a:ℝ}
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
local notation "PBlocks" => PSite n → PSite n → Λ → COp

def pushRadius (r:PSite n → PSite n → Λ → ℕ):Site n → Site n → Λ → ℕ:=
  fun x y l=>r ((neutralSite n).symm x) ((neutralSite n).symm y) l

def reflectedRegistration (T:RootedRoster k a) (F:PBlocks) (r:PSite n → PSite n → Λ → ℕ)
    (sites:PSite n≃T.X) (labels:Λ≃T.L)
    (h:∀ x y l,‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))=
      cost T.F T.d T.ρ a (sites x) (sites y) (labels l)):
    Registration T (pushBlocks F) (pushRadius r) where
  sites:=(neutralSite n).symm.trans sites
  labels:=labels
  same:=by
    intro x y l
    unfold blockCost pushRadius
    rw [pushBlocks_norm]
    exact h _ _ _

end XuGap.ActualStationaryReflectedBlockCost948
end
#print axioms XuGap.ActualStationaryReflectedBlockCost948.reflectedRegistration
