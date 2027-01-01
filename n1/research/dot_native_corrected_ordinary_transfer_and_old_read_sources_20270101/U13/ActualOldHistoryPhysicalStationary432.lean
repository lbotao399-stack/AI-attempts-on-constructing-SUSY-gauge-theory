import ActualOldHistorySameXExplicitWick432
import ActualStationaryGraphHav432

/-! Direct frozen actual preceding stationary degree-one and
degree-two tensor bank in its own old centered chart. This
small exact source separates the stationary numerical type
from older unreplayed cumulative compression imports. Do
not invent a new measured tensor: its six fields below
are copied literally from the actual chronological state. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N:ℕ+}{Read:Type}

structure ActualOldHistoryPhysicalStationary432 (N:ℕ+) where
  inc:ActualStationaryAxisIncidence N
  key1:SpinSite N→SpinSite N→Type
  key2:SpinSite N→SpinSite N→Type
  decode1:∀i j,key1 i j→ActualStationaryGraphDegreeKey N 1 inc i j
  decode2:∀i j,key2 i j→ActualStationaryGraphDegreeKey N 2 inc i j
  G1:ActualStationaryGraphTensor N 1
  G2:ActualStationaryGraphTensor N 2

def ActualOldHistoryPhysicalStationary432.bank (G:ActualOldHistoryPhysicalStationary432 N)
    (X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readX:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  (actualStationaryAveragedDegreeBank G.inc G.key1 G.decode1 X cut G.G1 readX stride a).add
    (actualStationaryAveragedDegreeBank G.inc G.key2 G.decode2 X cut G.G2 readX stride a)

def actualOldHistoryStationaryReindex432
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (f:SpinSite N→SpinSite N):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path i j:=A.Path (f i) (f j)
  coeff i j p:=A.coeff (f i) (f j) p
  lift i j p:=A.lift (f i) (f j) p
  reads i j p:=A.reads (f i) (f j) p
  weight i j p:=A.weight (f i) (f j) p
  weight_nonneg i j p:=A.weight_nonneg (f i) (f j) p

def ActualOldHistoryPhysicalStationary432.incomingBank (G:ActualOldHistoryPhysicalStationary432 N)
    (s:ActualSmoothOccupiedStep)(X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readX:ActualStationaryLink N→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldField:Paper.GaugeField N:=fun e=>X (e.1+c,e.2)
  let oldRead:ActualStationaryLink N→List Read:=fun e=>readX (e.1+c,e.2)
  let old:=G.bank oldField (cut-c) oldRead 1 a
  actualOldHistoryStationaryReindex432 old (fun i=>(i.1-c,i.2))

def ActualOldHistoryPhysicalStationary432.incomingLiftIso
    (G:ActualOldHistoryPhysicalStationary432 N)(s:ActualSmoothOccupiedStep)
    (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (rU rV:ActualStationaryLink N→List Read)(a:ℝ):
    ActualOldColorPathLiftIso432 (G.incomingBank s U cut rU a) (G.incomingBank s V cut rV a):=
  -- Fixed degree roster, channel, color-Haar and physical lifts independent of U,V.
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

end Step17Source.Occupied.Marked
