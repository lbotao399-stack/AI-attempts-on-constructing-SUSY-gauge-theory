import XuGap.NativeGWFieldJTwice947
namespace XuGap.NativeGWFieldAntiunitary947
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeColorReality XuGap.ActualNativeQColor
open XuGap.NativePairSiteGram947
local instance : InnerProductSpace ℂ XuGap.MagneticSpin947.Spin := PiLp.innerProductSpace (fun _ : Fin 4 => ℂ)
local instance : InnerProductSpace ℂ ActualNativeQColor.SC := PiLp.innerProductSpace (fun _ : Fin 3 => XuGap.MagneticSpin947.Spin)
local instance (n : ℕ) [NeZero n] : InnerProductSpace ℂ (PiLp 2 (fun _ : Grid n => ActualNativeQColor.SC)) := PiLp.innerProductSpace (fun _ : Grid n => ActualNativeQColor.SC)
theorem fieldJ_inner {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):
    ⟪fieldJ u,fieldJ v⟫_ℂ=star ⟪u,v⟫_ℂ:=by
  rw [PiLp.inner_apply,PiLp.inner_apply,star_sum]
  exact Finset.sum_congr rfl (fun x _=>local_colorJ_inner (u x) (v x))


end
end XuGap.NativeGWFieldAntiunitary947
#print axioms XuGap.NativeGWFieldAntiunitary947.fieldJ_inner
