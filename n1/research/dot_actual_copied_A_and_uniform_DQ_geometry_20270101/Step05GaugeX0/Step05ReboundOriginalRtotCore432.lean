import Step05ReboundOriginalX0Core432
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

abbrev RawTopOriginalFineSlot432(N:ℕ+):Type:=Link N.val×Fin 3

def rawTopOriginalRfine432:
    Matrix (RawTopOriginalFineSlot432 N) (RawTopOriginalGaugeSite432 N) ℝ:=
  fun e q=>if e.2=q.2 then
    (if e.1.1=q.1 then 1 else 0)-
      (if advance e.1.1 e.1.2=q.1 then 1 else 0)
    else 0

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

def rawTopOriginalRtot432:
    Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalGaugeSite432 N) ℝ:=
  fun j q=>match j with
    | .inl e=>rawTopOriginalRfine432 N e q
    | .inr (y,c)=>-(if c=q.2 then
      (∑d:Fin JN→Box,if G.site y (rawTopOriginalCenterSample432 G y d)=q.1
        then (1:ℝ) else 0)/(Fintype.card (Fin JN→Box):ℝ) else 0)


end Step17Source.Occupied.Marked
