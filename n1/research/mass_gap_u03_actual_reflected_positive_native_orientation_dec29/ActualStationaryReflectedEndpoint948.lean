import XuGap.ActualStationaryReflectedPath948

/-! Actual translated endpoint of the reflected ordered signed word,
including every original winding label. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedEndpoint948
open XuGap.MagneticGrid
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeTorusWeight (torusShift torusShift_zero torusShift_add)
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryReflectedBandWidth948 XuGap.ActualStationaryReflectedPath948
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {n:ℕ} [NeZero n]

def originalEndpoint : Site n→List Step→Site n
  | x,[]=>x
  | x,s::l=>originalEndpoint (neighbor x s) l

theorem native_endpoint (x:Site n) (l:List Step):
    torusShift n (neutralSite n x) (displacement stepVector (l.map turnStep))=
      neutralSite n (originalEndpoint x l) := by
  induction l generalizing x with
  | nil=>simp [displacement,originalEndpoint,torusShift_zero]
  | cons s l ih=>
    have h:displacement stepVector ((s::l).map turnStep)=
      stepVector (turnStep s)+displacement stepVector (l.map turnStep):=by simp [displacement]
    rw [h,←torusShift_add,shift_neighbor,ih]
    rfl

theorem native_order_endpoint (x:Site n) (r:Index) (σ:AxisOrder):
    torusShift n (neutralSite n x) (turnA r)=neutralSite n (originalEndpoint x (orderWord r σ)):=by
  rw [←orderWord_displacement (turnA r) σ,orderWord_turn,native_endpoint]

def physicalEndpoint (x:Site n) (r:Index):Site n:=
  (neutralSite n).symm (torusShift n (neutralSite n x) (turnA r))

theorem physicalEndpoint_order (x:Site n) (r:Index) (σ:AxisOrder):
    physicalEndpoint x r=originalEndpoint x (orderWord r σ):=by
  unfold physicalEndpoint
  rw [native_order_endpoint,Equiv.symm_apply_apply]

theorem physicalEndpoint_iff (x y:Site n) (r:Index):
    torusShift n (neutralSite n x) (turnA r)=neutralSite n y ↔ physicalEndpoint x r=y := by
  unfold physicalEndpoint
  constructor
  · intro h; rw [h,Equiv.symm_apply_apply]
  · intro h; rw [←h,Equiv.apply_symm_apply]

end XuGap.ActualStationaryReflectedEndpoint948
end
#print axioms XuGap.ActualStationaryReflectedEndpoint948.native_endpoint
#print axioms XuGap.ActualStationaryReflectedEndpoint948.native_order_endpoint
#print axioms XuGap.ActualStationaryReflectedEndpoint948.physicalEndpoint_order
#print axioms XuGap.ActualStationaryReflectedEndpoint948.physicalEndpoint_iff
