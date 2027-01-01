import Step05ActualNativeJointP2Unified432
import Step05ReboundOriginalL0Core432
import Step05ActualNativePriorUnified432
import ActualOldNativeResidueGeometryUnified432

/-! Exact original direct emitter definitions, copied without
mathematical changes into the already checked native joint Q0
environment. No duplicate P2, geometry, frame, or old contour
modules are imported; the original literal A0 coefficient is
declared at its identical expression. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Classical Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
def actualA0LiteralCenteredPhysicalCoeff432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L)(i j:Fin 4)
    (z:LiftVector):ℝ:=
  actualPhysicalFourierCoefficient
    (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l)
      (actualA0CenteredResidueLift432 step r)) z i j

variable (N M:ℕ+)
local instance emitterN : NeZero N.val:=⟨N.ne_zero⟩
local instance emitterM : NeZero M.val:=⟨M.ne_zero⟩
def rawTopOriginalNativeStationaryA0432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:RawTopPhysicalPotential432 M.val):RawTopPhysicalPotential432 N.val:=
  fun e c=>∑'z:LiftVector,∑j:Fin 4,
    actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
      (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 j z*
    B (actualA0OriginalNativeSiteOfCoord432
      (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+
        (z k:ZMod M.val)),j) c

/-- The actual centered primary stationarity representative
v_B=(A0 B,0), not a root-relative substitute. -/
def rawTopOriginalNativeStationaryTangent432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:RawTopPhysicalPotential432 M.val):RawTopOriginalJointTangent432 N M→ℝ
  | .inl (e,c)=>rawTopOriginalNativeStationaryA0432 N M steps step B e c
  | .inr _=>0

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

def rawTopOriginalNativeJointP3_432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432)
    (v:RawTopOriginalJointTangent432 N M→ℝ)(B:RawTopPhysicalPotential432 M.val):ℝ:=
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A:=rawTopOriginalJointFine432 N M v
  let χ:=rawTopOriginalJointFrame432 N M v
  rawTopOrdinaryFineP3_432 N steps row cut center A+
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδ A χ B 3+
    rawTopDirectC3Leading432 N cut 0 old3 A

def rawTopOriginalNativeJointP4_432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (v:RawTopOriginalJointTangent432 N M→ℝ)(B:RawTopPhysicalPotential432 M.val):ℝ:=
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A:=rawTopOriginalJointFine432 N M v
  let χ:=rawTopOriginalJointFrame432 N M v
  rawTopOrdinaryFineP4_432 N steps row cut center A+
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδ A χ B 4+
    rawTopDirectC3Quartic432 N cut 0 old3 A+
    rawTopDirectC4Leading432 N cut 0 old4 A

def rawTopOriginalNativeCubicForce432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432)
    (B:RawTopPhysicalPotential432 M.val):RawTopOriginalJointTangent432 N M→ℝ:=
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  fun j=>fderiv ℝ (fun s:ℝ=>rawTopOriginalNativeJointP3_432 N M G rad a b hδ
    steps step row cut old3 (v+s • rawTopOriginalNativeUnit432 N M j) B) 0 1

def rawTopOriginalNativeOutputCubic432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(B:RawTopPhysicalPotential432 M.val):ℝ:=
  rawTopOriginalNativeJointP3_432 N M G rad a b hδ steps step row cut old3
    (rawTopOriginalNativeStationaryTangent432 N M steps step B) B

def rawTopOriginalNativeOutputQuartic432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (B:RawTopPhysicalPotential432 M.val):ℝ:=
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  let f:=rawTopOriginalNativeCubicForce432 N M G rad a b hδ steps step row cut old3 B
  let L0:=rawTopOriginalL0432 N M G rad step
  let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδ steps step row cut+L0ᵀ*L0
  rawTopOriginalNativeJointP4_432 N M G rad a b hδ steps step row cut old3 old4 v B-
    (1/2:ℝ)*dotProduct f (Q⁻¹ *ᵥ f)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalNativeOutputCubic432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalNativeOutputQuartic432
