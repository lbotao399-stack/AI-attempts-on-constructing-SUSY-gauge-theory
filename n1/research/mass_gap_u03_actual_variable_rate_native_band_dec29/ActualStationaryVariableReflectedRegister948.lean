import XuGap.ActualStationaryVariableTerminalRegister948
import XuGap.ActualStationaryReflectedBlockCost948

/-! Original physical site and coefficient-norm registration before
rate choice, transported by actual reflected unitary. No new native
root geometry and no hidden equality after changing rate. -/
noncomputable section
namespace XuGap.ActualStationaryVariableReflectedRegister948
open XuGap.MagneticGrid
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryReflectedTerminalReg948 XuGap.ActualStationaryReflectedBlockCost948
open XuGap.ActualStationaryVariableTerminalRegister948
variable {n:ℕ} [NeZero n] {Λ:Type*} {k:ℕ} {b:ℝ}
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site

def physical_rate_free (T:RootedRoster k b) (F:PSite n → PSite n → Λ → COp)
    (r:PSite n→PSite n→Λ→ℕ) (sites:PSite n≃T.X) (labels:Λ≃T.L)
    (hN:∀ x y l,‖F x y l‖=‖T.F.coefficient (sites x) (sites y) (labels l)‖)
    (hR:∀ x y l,(r x y l:ℝ)=completeRadius T.d T.ρ (sites x) (sites y)
      (T.F.marks (sites x) (sites y) (labels l))):
    RateFreeRegistration T (pushBlocks F) (pushRadius r) where
  sites:=(neutralSite n).symm.trans sites
  labels:=labels
  sameNorm:=by
    intro x y l
    rw [pushBlocks_norm]
    exact hN _ _ _
  sameRadius:=by
    intro x y l
    exact hR _ _ _

end XuGap.ActualStationaryVariableReflectedRegister948
end
#print axioms XuGap.ActualStationaryVariableReflectedRegister948.physical_rate_free
