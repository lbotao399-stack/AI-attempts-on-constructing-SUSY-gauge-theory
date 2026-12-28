import XuGap.NativePairLocalColorJ947
import XuGap.NativeReflectedGrid947
namespace XuGap.NativeGWFieldAntiunitary947
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeColorReality XuGap.ActualNativeQColor
open XuGap.NativePairSiteGram947

def fieldJ {n:ℕ} [NeZero n] (u:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC):=
  (WithLp.equiv 2 (Grid n→ActualNativeQColor.SC)).symm (fun x=>colorJ (u x))

theorem fieldJ_twice {n:ℕ} [NeZero n] (u:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):fieldJ (fieldJ u)= -u:=by
  apply PiLp.ext
  intro x
  exact colorJ_sq (u x)


end
end XuGap.NativeGWFieldAntiunitary947
#print axioms XuGap.NativeGWFieldAntiunitary947.fieldJ_twice
