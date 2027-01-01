import Step05ReboundOriginalRtotCore432
import ActualOldNativeParentPathLipschitzRebound432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance rfWeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance rfWeightM:NeZero M.val:=⟨M.ne_zero⟩
local instance rfWeightMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def rawTopNativeFineGaugeAnchor432(L:ℕ)(q:RawTopOriginalGaugeSite432 N):NativeSite M.val:=
  nativeCenteredParent (m:=M.val) L q.1

def rawTopNativeFineSlotAnchor432(L:ℕ)(e:RawTopOriginalFineSlot432 N):NativeSite M.val:=
  nativeCenteredParent (m:=M.val) L e.1.1


end Step17Source.Occupied.Marked
