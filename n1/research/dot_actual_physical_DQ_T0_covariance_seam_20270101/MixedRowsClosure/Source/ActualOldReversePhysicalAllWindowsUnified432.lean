import ActualOldNativeCanonicalHeldCovariance432
import ActualOldNativePhysicalWindowResidualUnified432

namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.Sprint19 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- The true same midpoint window at every physical color
coordinate, including inactive identity positions, for the
determinant pair. On the active subset it is exactly A0.w.patch
when A0 is the literal native selected held chart. -/
def actualOldReversePhysicalAllWindows432(L:ℕ)(r:ℝ):
    NativeWindowRoster (Link N.val×Fin 3) where
  patch q:=actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) q.1
  center q:=by simp [actualOldOrdinaryMidpointWindow432,nativeSupSelf]

end
end Step17Source.Occupied.Marked
