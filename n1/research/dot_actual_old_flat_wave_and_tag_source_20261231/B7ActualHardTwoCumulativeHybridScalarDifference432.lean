import ActualOldCumulativeHybridScalarDifference432
import ActualStationaryScalarHav432
import B7ActualOrdinarySameXMeasuredTemplateHeld432
/-! Hard-two-start native ordinary SAME-X alternative: actual true
cumulative region scalar difference, using EXISTING hard-two initial
metric stationary Iout bank (not old Wilson). Reuse literal old
geometry/dressed word algebra only, no old scalar. Mathematically
same raw hybrid support, fixed region query and selected read list.
No numerical source or native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}{q:ℕ}
def actualHardTwoStationaryScalarAveragedIReads432
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (r:ActualStationaryLink N→List Read)(i j:Slot N)
    (p:(actualStationaryScalarAveragedIout inc Rin gaugeHs σ U cut stride a keepR keepJ).Path i j):
    List Read:=
  match p with
  | .inl k=>actualStationaryScalarHRead inc keepR r k.val
  | .inr k=>actualStationaryUnitHRead keepJ r k.val

/-- Prior scalar I uses the true previous chart, at each current
centered hybrid (same shift as actualOrdinaryIncomingScalarOnXHav,
but the correct hard-two-start unit kernel). -/
def actualHardTwoCumulativeHybridScalar432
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
  actualStationaryScalarAveragedIout inc Rin gaugeHs σ oldV cutF 1 a keepR keepJ

def actualHardTwoCumulativeHybridScalarReads432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)
    (X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(i j:Slot N)
    (p:(actualHardTwoCumulativeHybridScalar432 s cutF X Vstar regionOf stage
      gaugeHs σ inc Rin a keepR keepJ).Path i j)):List Read:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let V:=actualHybridMidField432 X Vstar regionOf stage
  let oldV:Paper.GaugeField N:=fun e=>V (e.1+c,e.2)
  let r:=actualOldHybridSignReadMap432 rX rVs query regionOf stage
  let oldRead:=fun e:ActualStationaryLink N=>r (e.1+c,e.2)
  actualHardTwoStationaryScalarAveragedIReads432 inc Rin gaugeHs σ oldV cutF 1 a keepR keepJ oldRead i j p

/-- Exact same physical scalar root path difference I_older−I_newest,
one term with both actual read lists. No separate graph exponent
or scalar extraction repeated in each region. -/
def actualHardTwoCumulativeHybridScalarDifference432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (i:Slot N)
    (p:(actualHardTwoCumulativeHybridScalar432 s cutF X Vstar regionOf (j.val+1)
      gaugeHs σ inc Rin a keepR keepJ).Path i i)):ℂ:=
  (actualHardTwoCumulativeHybridScalar432 s cutF X Vstar regionOf j.val
      gaugeHs σ inc Rin a keepR keepJ).coef i i p-
    (actualHardTwoCumulativeHybridScalar432 s cutF X Vstar regionOf (j.val+1)
      gaugeHs σ inc Rin a keepR keepJ).coef i i p

def actualHardTwoCumulativeHybridScalarDifferenceReads432
    (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(i:Slot N)
    (p:(actualHardTwoCumulativeHybridScalar432 s cutF X Vstar regionOf (j.val+1)
      gaugeHs σ inc Rin a keepR keepJ).Path i i)):List Read:=
  actualHardTwoCumulativeHybridScalarReads432 s cutF X Vstar regionOf j.val
    gaugeHs σ inc Rin a keepR keepJ rX rVs query i i p ++
  actualHardTwoCumulativeHybridScalarReads432 s cutF X Vstar regionOf (j.val+1)
    gaugeHs σ inc Rin a keepR keepJ rX rVs query i i p


/-- Actual SAME-X measured ordinary bundle, true current hybrid
endpoint fields and same incoming measured scalar on each stage.
B is the actual selected bundle from the measured template caller;
regionOf is the genuine padded selected changed region query.
No independent fields for the two scalar ends. -/
def actualHardTwoMeasuredBundleHybridScalarDifference432
    {M:ℕ+}{Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (T:ActualOrdinaryStationaryPhysicalTemplate N M Read Key I)
    (B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (keepR:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (i:Slot N)
    (p:(actualHardTwoCumulativeHybridScalar432 T.spinStep T.cutF
      B.located.X B.located.Vstar regionOf (j.val+1)
      T.gaugeHs σin incIn Rin T.a keepR keepJ).Path i i):ℂ :=
  actualHardTwoCumulativeHybridScalarDifference432 T.spinStep T.cutF
    B.located.X B.located.Vstar regionOf j
    T.gaugeHs σin incIn Rin T.a keepR keepJ i p

def actualHardTwoMeasuredBundleHybridScalarDifferenceReads432
    {M:ℕ+}{Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (T:ActualOrdinaryStationaryPhysicalTemplate N M Read Key I)
    (B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (keepR:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (rVs query:(Paper.Lattice N×Fin 4)→List Read)
    (i:Slot N)
    (p:(actualHardTwoCumulativeHybridScalar432 T.spinStep T.cutF
      B.located.X B.located.Vstar regionOf (j.val+1)
      T.gaugeHs σin incIn Rin T.a keepR keepJ).Path i i):List Read :=
  actualHardTwoCumulativeHybridScalarDifferenceReads432 T.spinStep T.cutF
    B.located.X B.located.Vstar regionOf j T.gaugeHs σin incIn Rin T.a keepR keepJ
    T.spinReadX (rVs ∘ actualCenteredFineRead N T.spinStep.L T.cutF) query i p

end
end Step17Source.Occupied.Marked
