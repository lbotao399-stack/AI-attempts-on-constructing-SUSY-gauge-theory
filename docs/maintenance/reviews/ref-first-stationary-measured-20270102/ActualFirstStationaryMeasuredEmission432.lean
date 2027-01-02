import ActualFirstStationaryMeasuredLiftCoefficient432

/-! Literal emission of measured first G1 then varying-H G2,
using constructive geometric keys and normalized color/spin
projection, with actual complete read map. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.StationaryHav
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualStationarySignedAxialIncidence432
open scoped BigOperators Matrix
variable {M:ℕ+}{Read:Type}

structure ActualFirstMeasuredDegreeKey432(k:ℕ)(i j:SpinSite M)(lower:ℤ) where
  displacement:LiftVector
  endpoint:actualOccupiedPaperRouteEnd i.1 (canonicalRoute displacement)=j.1
  shortest:∀μ:Fin 4,2*(displacement μ).natAbs≤M.val
  decoded:FirstStationaryLiftDecodeKey432 M k (canonicalRoute displacement) lower
  centered:∀q:Fin k,∀μ:Fin 4,
    lower≤(decoded.arg q).1 μ ∧ (decoded.arg q).1 μ<lower+(M.val:ℤ)

/-- Each based path is charged its complete route prefix,
positive face/winding and inverse prefix; original spare
length rate must cover this true weight, never endpoint
norm alone. -/
def actualFirstMeasuredDegreeLength432 {k:ℕ}{i j:SpinSite M}{lower:ℤ}
    (p:ActualFirstMeasuredDegreeKey432 k i j lower):ℕ:=
  (canonicalRoute p.displacement).length+
    ∑q:Fin k,(firstStationaryBasedLoop432 M.val
      (firstStationarySelectedHit432 M k (canonicalRoute p.displacement) lower p.decoded q)).length

def actualFirstMeasuredPeriodicBank432(k:ℕ)(lower:ℤ)(U:Paper.GaugeField M)
    (readMap:(Paper.Lattice M×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (Coeff:∀i j:SpinSite M, LiftVector→(Fin k→FirstStationaryLiftArgument432)→
      (Fin k→Fin 3)→ActualColorBlock):ActualCountableColorPath (SpinSite M) (SpinSite M) Read where
  Path i j:=ActualFirstMeasuredDegreeKey432 k i j lower
  coeff i j p:=firstStationaryLiftGraphValue432 M k U i.1
    (canonicalRoute p.displacement) lower p.decoded (Coeff i j p.displacement)
  lift _ _ p:=fun μ=>(stride:ℤ)*p.displacement μ
  reads i j p:=firstStationaryLiftFullReads432 M k readMap i.1
    (canonicalRoute p.displacement) lower p.decoded
  weight _ _ p:=Real.exp(a*stride*actualFirstMeasuredDegreeLength432 p)
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

def actualFirstMeasuredAveragedBank432(k:ℕ)(lower:ℤ)(U:Paper.GaugeField M)
    (cut:Paper.Lattice M)(readMap:(Paper.Lattice M×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (Coeff:∀i j:SpinSite M,LiftVector→(Fin k→FirstStationaryLiftArgument432)→
      (Fin k→Fin 3)→ActualColorBlock):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  physicalAveragedGraph
    (fun h t=>actualFirstMeasuredPeriodicBank432 k lower (physicalPullback h t U)
      (readMap∘physicalPositiveRead h t) stride a Coeff) cut stride

variable {N:ℕ+}
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(tree:ActualStationaryPaperTree (N*2))
  (η K a:ℝ)(readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)(lower:ℤ)

local notation "cc"=>actualCenteredCoarseCut M cutOut
local notation "ro"=>readC∘actualCenteredCoarseRead M cutOut

/-- Fixed measured Y1 color tensor, same raw −1 stationary
source. Use actual normalized Haar projector once. -/
def actualFirstMeasuredEmittedG1_432(U:Paper.GaugeField M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstMeasuredAveragedBank432 1 lower U cc ro step.L a
    (fun i j d arg c ca cb=>firstColorGraphDegreeOne
      (fun col=>actualFirstMeasuredLiftY1_432 step hNM cutN cutOut tree η K a readX readC
        i j d (arg 0) (col 0)) c ca cb)

def actualFirstMeasuredEmittedG1Germ432(B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstMeasuredEmittedG1_432 step hNM cutN cutOut tree η K a readX readC lower
    (actualFirstStationaryW0FromOutput432 B)

def actualFirstMeasuredEmittedG2_432(U:Paper.GaugeField M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstMeasuredAveragedBank432 2 lower U cc ro step.L a
    (fun i j d arg c ca cb=>firstColorGraphDegreeTwo
      (actualFirstMeasuredLiftY2_432 step hNM cutN cutOut tree η K a readX readC
        (actualFirstMeasuredEmittedG1Germ432 step hNM cutN cutOut tree η K a readX readC lower)
        i j d arg) c ca cb)

def actualFirstMeasuredEmittedGout432(U:Paper.GaugeField M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  (actualFirstMeasuredEmittedG1_432 step hNM cutN cutOut tree η K a readX readC lower U).add
    (actualFirstMeasuredEmittedG2_432 step hNM cutN cutOut tree η K a readX readC lower U)

end Step17Source.Occupied.Marked.OlderReferenceFirst
