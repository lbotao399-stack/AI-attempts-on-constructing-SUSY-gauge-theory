import Step05ActualOriginalOrdinaryDirectPriorJet432
import Step05ActualOriginalCenteredJointNoiseDirect432
import ActualOrdinaryRegisteredRawCenteredCoordinate432
import ActualOrdinaryA0LiteralCenteredWeightedPhysicalCover432
import ActualOldBareHistoryDefinitionCore432

/-! Literal direct original ordinary stationary Taylor ingredients
on the native physical complete joint tangent. No missing old
F1/F2/F3 emitter or independent fit. Native physical A0 from
the actual original registered centered residue/parent source
on the bare ordinary history, true normalized predictor and
weighted center, genuine prior canonical banks. -/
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

abbrev RawTopOriginalJointTangent432(N M:ℕ+):Type:=
  (Link N.val×Fin 3)⊕(Site M.val×Fin 3)

def rawTopOriginalJointFine432
    (v:RawTopOriginalJointTangent432 N M→ℝ):RawTopPhysicalPotential432 N.val:=
  fun e c=>v (.inl (e,c))

def rawTopOriginalJointFrame432
    (v:RawTopOriginalJointTangent432 N M→ℝ):Site M.val→Fin 3→ℝ:=
  fun y c=>v (.inr (y,c))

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

/-- Actual joint homogeneous physical Taylor polynomials P2,
P3, P4 at the same ordinary group field and prior banks.
The exact original row constants and genuine signed center
of the current step are used. The prior banks are the actual
unaveraged universal children, not newly fitted arrays. -/
def rawTopOriginalNativeJointP2_432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (v:RawTopOriginalJointTangent432 N M→ℝ)(B:RawTopPhysicalPotential432 M.val):ℝ:=
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A:=rawTopOriginalJointFine432 N M v
  let χ:=rawTopOriginalJointFrame432 N M v
  rawTopOrdinaryFineP2_432 N steps row cut center A+
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδ A χ B 2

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

def rawTopOriginalNativeUnit432
    (i:RawTopOriginalJointTangent432 N M):RawTopOriginalJointTangent432 N M→ℝ:=
  fun j=>if j=i then 1 else 0

def rawTopOriginalNativeJointq432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N):
    Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun i j=>
    let P:=fun v=>rawTopOriginalNativeJointP2_432 N M G rad a b hδ steps step row cut v 0
    let ei:=rawTopOriginalNativeUnit432 N M i
    let ej:=rawTopOriginalNativeUnit432 N M j
    P (ei+ej)-P ei-P ej

def rawTopOriginalNativeCubicForce432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432)
    (B:RawTopPhysicalPotential432 M.val):RawTopOriginalJointTangent432 N M→ℝ:=
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  fun j=>fderiv ℝ (fun s:ℝ=>rawTopOriginalNativeJointP3_432 N M G rad a b hδ
    steps step row cut old3 (v+s • rawTopOriginalNativeUnit432 N M j) B) 0 1

end Step17Source.Occupied.Marked
