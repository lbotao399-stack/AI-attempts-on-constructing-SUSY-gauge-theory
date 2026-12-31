import ActualOldHistoryPhysicalStationary432
import ActualOldStationaryGraphPathMeasurable432
import ActualOldFixedPhysicalPathBorel432

/-! The actual frozen chronological stationary tensors, both
degree banks and their exact incoming old-coordinate endpoint
reindex give the literal same path Borel certificate. No
independent Gin/Gout numerical fit or raw chart reset. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
noncomputable section
variable {N:ℕ+}{Read Z:Type}[MeasurableSpace Z]

def actualOldHistoryStationaryDegreeBorel432{k:ℕ}
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable(fun z=>U z e))
    (inc:ActualStationaryAxisIncidence N)
    (Key:SpinSite N→SpinSite N→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
    (cut:Paper.Lattice N)(B:ActualStationaryGraphTensor N k)
    (readMap:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)(z0:Z):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read where
  Path:=(actualStationaryAveragedDegreeBank inc Key decode (U z0) cut B readMap stride a).Path
  coeff z:=(actualStationaryAveragedDegreeBank inc Key decode (U z) cut B readMap stride a).coeff
  lift:=(actualStationaryAveragedDegreeBank inc Key decode (U z0) cut B readMap stride a).lift
  reads z:=(actualStationaryAveragedDegreeBank inc Key decode (U z) cut B readMap stride a).reads
  weight z:=(actualStationaryAveragedDegreeBank inc Key decode (U z) cut B readMap stride a).weight
  weight_nonneg z:=(actualStationaryAveragedDegreeBank inc Key decode (U z) cut B readMap stride a).weight_nonneg
  measurableCoeff:=actualOldStationaryAveragedDegreeCoeffMeasurable432 U hU
    inc Key decode cut B readMap stride a z0

def actualOldHistoryStationaryBorel432
    (G:ActualOldHistoryPhysicalStationary432 N)
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable(fun z=>U z e))
    (cut:Paper.Lattice N)(readMap:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)(z0:Z):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  (actualOldHistoryStationaryDegreeBorel432 U hU G.inc G.key1 G.decode1 cut G.G1 readMap stride a z0).add
    (actualOldHistoryStationaryDegreeBorel432 U hU G.inc G.key2 G.decode2 cut G.G2 readMap stride a z0)

theorem actualOldHistoryStationaryBorel_bank432
    (G:ActualOldHistoryPhysicalStationary432 N)
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable(fun z=>U z e))
    (cut:Paper.Lattice N)(readMap:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)(z0 z:Z):
    (actualOldHistoryStationaryBorel432 G U hU cut readMap stride a z0).bank z=
      G.bank (U z) cut readMap stride a:=rfl

def actualOldHistoryStationaryBorelReindex432
    (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (f:SpinSite N→SpinSite N):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read where
  Path i j:=A.Path (f i) (f j)
  coeff z i j:=A.coeff z (f i) (f j)
  lift i j:=A.lift (f i) (f j)
  reads z i j:=A.reads z (f i) (f j)
  weight z i j:=A.weight z (f i) (f j)
  weight_nonneg z i j:=A.weight_nonneg z (f i) (f j)
  measurableCoeff i j:=A.measurableCoeff (f i) (f j)

def actualOldHistoryStationaryIncomingBorel432
    (G:ActualOldHistoryPhysicalStationary432 N)(s:ActualSmoothOccupiedStep)
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable(fun z=>U z e))
    (cut:Paper.Lattice N)(readMap:ActualStationaryLink N→List Read)(a:ℝ)(z0:Z):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  actualOldHistoryStationaryBorelReindex432
    (actualOldHistoryStationaryBorel432 G (fun z e=>U z (e.1+c,e.2))
      (fun e=>hU (e.1+c,e.2)) (cut-c) (fun e=>readMap (e.1+c,e.2)) 1 a z0)
    (fun i=>(i.1-c,i.2))

theorem actualOldHistoryStationaryIncomingBorel_bank432
    (G:ActualOldHistoryPhysicalStationary432 N)(s:ActualSmoothOccupiedStep)
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable(fun z=>U z e))
    (cut:Paper.Lattice N)(readMap:ActualStationaryLink N→List Read)(a:ℝ)(z0 z:Z):
    (actualOldHistoryStationaryIncomingBorel432 G s U hU cut readMap a z0).bank z=
      G.incomingBank s (U z) cut readMap a:=rfl

end Step17Source.Occupied.Marked
