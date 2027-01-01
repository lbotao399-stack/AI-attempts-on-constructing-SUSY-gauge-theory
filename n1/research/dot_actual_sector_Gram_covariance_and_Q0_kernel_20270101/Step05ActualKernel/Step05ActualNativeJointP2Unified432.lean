import Step05ActualNativeFineClassicalUnified432
import Step05ReboundOriginalJointTotalFrameCore432

/-! Literal original P2 and polarization q without conflicting prior bank definitions. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def rawTopOrdinaryFineP2Channel432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  (1/2)*∑e:Site N.val×HistTwo×Fin 3,
    (row.cdfine*(rawTopOrdinaryPhysicalFineTaylorF432 N A e 1)^2+
      (rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e 1)^2)

def rawTopOrdinaryFineP2_432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopOrdinaryFineP2Channel432 N steps row
    (rawTopOrdinarySignedPotential432 N cut center h A))/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

def rawTopOriginalNativeJointP2_432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (v:RawTopOriginalJointTangent432 N M→ℝ)(B:RawTopPhysicalPotential432 M.val):ℝ:=
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A:=rawTopOriginalJointFine432 N M v
  let χ:=rawTopOriginalJointFrame432 N M v
  rawTopOrdinaryFineP2_432 N steps row cut center A+
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδ A χ B 2

def rawTopOriginalNativeJointq432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N):
    Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun i j=>
    let P:=fun v=>rawTopOriginalNativeJointP2_432 N M G rad a b hδ steps step row cut v 0
    let ei:=rawTopOriginalNativeUnit432 N M i
    let ej:=rawTopOriginalNativeUnit432 N M j
    P (ei+ej)-P ei-P ej


end Step17Source.Occupied.Marked
