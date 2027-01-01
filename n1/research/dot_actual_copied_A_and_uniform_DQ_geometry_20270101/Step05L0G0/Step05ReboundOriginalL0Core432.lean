import Step05ReboundOriginalRtotCore432
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Literal primary (9.5),(9.7)-(9.9),(9.22) finite physical
gauge completion for the direct original ordinary stationary
emitter. The root/frame member is read from the actual
registered geometry; its genuine existence/uniqueness and
protected centered branch are the original receipts, not a
new chosen numerical matrix. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Classical
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def rawTopOriginalPfine432:
    Matrix (RawTopOriginalFineSlot432 N) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun e j=>if j=.inl e then 1 else 0

def rawTopOriginalG0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ:=
  (rawTopOriginalRfine432 N)ᵀ*rawTopOriginalRfine432 N+
    ((step.L:ℝ)⁻¹)^2 • 1

def rawTopOriginalT0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ:=
  ((step.L:ℝ)⁻¹)^2 • (rawTopOriginalG0432 N step)⁻¹

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

def rawTopOriginalL0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalJointTangent432 N M) ℝ:=
  let T:=rawTopOriginalT0432 N step
  (1+T+T^2+T^3)*(rawTopOriginalRfine432 N)ᵀ*rawTopOriginalPfine432 N M+
    ((step.L:ℝ)⁻¹)^2 • (T^3*rawTopOriginalX0432 N M G rad step)


end Step17Source.Occupied.Marked
