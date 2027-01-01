import ActualOldCumulativeDressedDuhamelWords432
import ActualStationaryScalarHav432
import ActualOldSingleGridGaugeHistory432

/-! Actual later old scalar dressing per hybrid. Crucial old gauge
unit H uses the SINGLE-GRID initial Wilson pole split, not the
compound hard-two initial carrier in author-target cumulative
scalar helper. Same frozen measured previous R tensor and uf;
complete H/translation/color moment, actual previous chart and
actual two based loops at each chosen scalar path. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}{q:ℕ}

def actualOldStationaryHistoryOutputMetric432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualModifiedH (actualOldDiagonalHistory432 gaugeHs) σ p

theorem actualOldStationaryHistoryOutputMetric_zero432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ):
    actualOldStationaryHistoryOutputMetric432 gaugeHs σ 0=1:=by
  unfold actualOldStationaryHistoryOutputMetric432
  exact actualStationaryModifiedHAtZero _ (actualOldHistoryNormalized432 gaugeHs) σ

def actualOldStationaryHistoryUnitCoeff432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(z:LiftVector)
    (p q:ActualStationaryPlane):ℝ:=
  (1/2:ℝ)*actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (actualOldStationaryHistoryOutputMetric432 gaugeHs σ))
    z (actualStationaryPlaneHistFace p) (actualStationaryPlaneHistFace q)

def actualOldStationaryHistoryUnitPairValue432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField N)
    (u:Paper.Lattice N)(p:ActualStationaryFirstUnitKey):ℂ:=
  (actualOldStationaryHistoryUnitCoeff432 gaugeHs σ p.shift p.first p.second:ℂ)*
    ∑c:Fin 3,actualStationaryBasedValue U u (actualStationaryFirstUnitLeft p) c*
      actualStationaryBasedValue U u (actualStationaryFirstUnitRight p) c

def actualOldStationaryScalarAveragedJBank432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keep:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot N) (Slot N) where
  Path i j:={p:ActualStationaryUnitHKey keep //
    i=j ∧ actualFirstStationaryScalarRootSlot cut (actualStationaryUnitHRoot keep p)=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=
    let k:=p.val
    (1/((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))) *
      actualOldStationaryHistoryUnitPairValue432 gaugeHs σ
        (actualStationaryHPullField k.2.1 k.1 U) k.2.2.val.1 k.2.2.val.2
  weight _ _ p:=Real.exp (a*stride*(actualFirstStationaryUnitRootLength p.val.2.2.val))
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

def actualOldStationaryScalarAveragedI432
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot N) (Slot N):=
  actualStationaryIoutPath432
    (actualStationaryScalarAveragedRBank inc Rin U cut stride a keepR)
    (actualOldStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ)
    (actualStationaryMeasuredUf inc Rin:ℂ)

/-- Actual scalar role read decoder: same signed H/translation
key and complete pair of based curvature reads. -/
def actualOldStationaryScalarAveragedIReads432
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (r:ActualStationaryLink N→List Read)(i j:Slot N)
    (p:(actualOldStationaryScalarAveragedI432 inc Rin gaugeHs σ U cut stride a keepR keepJ).Path i j):
    List Read:=
  match p with
  | .inl k=>actualStationaryScalarHRead inc keepR r k.val
  | .inr k=>actualStationaryUnitHRead keepJ r k.val

/-- Prior scalar I uses the true previous chart, at each current
centered hybrid (same shift as actualOrdinaryIncomingScalarOnXHav,
but the correct old diagonal unit kernel). -/
def actualOldCumulativeHybridScalar432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)
    (X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot N) (Slot N):=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let V:=actualHybridMidField432 X Vstar regionOf stage
  let oldV:Paper.GaugeField N:=fun e=>V (e.1+c,e.2)
  actualOldStationaryScalarAveragedI432 inc Rin gaugeHs σ oldV cutF 1 a keepR keepJ

def actualOldCumulativeHybridScalarReads432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)
    (X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(i j:Slot N)
    (p:(actualOldCumulativeHybridScalar432 s cutF X Vstar regionOf stage
      gaugeHs σ inc Rin a keepR keepJ).Path i j)):List Read:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let V:=actualHybridMidField432 X Vstar regionOf stage
  let oldV:Paper.GaugeField N:=fun e=>V (e.1+c,e.2)
  let r:=actualOldHybridSignReadMap432 rX rVs query regionOf stage
  let oldRead:=fun e:ActualStationaryLink N=>r (e.1+c,e.2)
  actualOldStationaryScalarAveragedIReads432 inc Rin gaugeHs σ oldV cutF 1 a keepR keepJ oldRead i j p

/-- Exact same physical scalar root path difference I_older−I_newest,
one term with both actual read lists. No separate graph exponent
or scalar extraction repeated in each region. -/
def actualOldCumulativeHybridScalarDifference432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (i:Slot N)
    (p:(actualOldCumulativeHybridScalar432 s cutF X Vstar regionOf (j.val+1)
      gaugeHs σ inc Rin a keepR keepJ).Path i i)):ℂ:=
  (actualOldCumulativeHybridScalar432 s cutF X Vstar regionOf j.val
      gaugeHs σ inc Rin a keepR keepJ).coef i i p-
    (actualOldCumulativeHybridScalar432 s cutF X Vstar regionOf (j.val+1)
      gaugeHs σ inc Rin a keepR keepJ).coef i i p

def actualOldCumulativeHybridScalarDifferenceReads432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(i:Slot N)
    (p:(actualOldCumulativeHybridScalar432 s cutF X Vstar regionOf (j.val+1)
      gaugeHs σ inc Rin a keepR keepJ).Path i i)):List Read:=
  actualOldCumulativeHybridScalarReads432 s cutF X Vstar regionOf j.val
    gaugeHs σ inc Rin a keepR keepJ rX rVs query i i p ++
  actualOldCumulativeHybridScalarReads432 s cutF X Vstar regionOf (j.val+1)
    gaugeHs σ inc Rin a keepR keepJ rX rVs query i i p

end
end Step17Source.Occupied.Marked
