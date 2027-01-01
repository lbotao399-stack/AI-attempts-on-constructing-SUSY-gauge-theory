import ActualOldCumulativeHybridScalarDifference432
import ActualStationaryScalarHav432

/-! Actual OLD ordinary cumulative scalar (not the hard-two
initial gauge carrier). Previous frozen scalar in its old chart,
output measured R/J in current chart, one actual rooted log and
one raw coarse clipped action Scl. All diagonal physical labels
remain distinct before the signed scalar exponent. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open scoped Matrix BigOperators
noncomputable section
variable {N M:ℕ+}{Read:Type}

def actualOldOrdinaryIncomingScalarFine432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutF:Paper.Lattice N)(gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot N) (Slot N):=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldX:Paper.GaugeField N:=fun e=>B.located.X (e.1+c,e.2)
  actualOldStationaryScalarAveragedI432 inc Rin gaugeHs σ oldX cutF 1 a keepR keepJ

def actualOldOrdinaryIncomingScalarOnX432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot M) (Slot M):=
  actualOrdinaryScalarToParent
    (actualOldOrdinaryIncomingScalarFine432 s B cutF gaugeHs σ inc Rin a keepR keepJ)
    s.L cutF cutC

def actualOldOrdinaryIncomingScalarReads432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
    (rX:ActualStationaryLink N→List Read)(i j:Slot M)
    (p:(actualOldOrdinaryIncomingScalarOnX432 s B cutF cutC gaugeHs σ
      inc Rin a keepR keepJ).Path i j)):List Read:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldX:Paper.GaugeField N:=fun e=>B.located.X (e.1+c,e.2)
  let oldRead:=fun e:ActualStationaryLink N=>rX (e.1+c,e.2)
  actualOldStationaryScalarAveragedIReads432 inc Rin gaugeHs σ oldX cutF 1 a
    keepR keepJ oldRead p.val.1 p.val.1 p.val.2

/-- Exact old previous physical scalar trace is routed once,
without multiplying by spin, color or parent count. -/
theorem actualOldOrdinaryIncomingScalarTrace432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    Matrix.trace (signed (actualOldOrdinaryIncomingScalarOnX432 s B cutF cutC gaugeHs σ
      inc Rin a keepR keepJ))=
    Matrix.trace (signed (actualOldOrdinaryIncomingScalarFine432 s B cutF gaugeHs σ
      inc Rin a keepR keepJ)):=by
  unfold actualOldOrdinaryIncomingScalarOnX432
  exact actualOrdinaryScalarParentTrace _ _ _ _

/-- Actual old coarse stationary R/J from the same measured Rout
and old gauge history, true occupied compression log, original
full Scl on RAW coarse W supplied as its own complete path bank.
Iin is the old routed previous scalar, not another vacuum factor. -/
def actualOldOrdinaryCumulativeScalarComplete432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutC:Paper.Lattice M)(gaugeOut:List ActualOrdinaryHistoryStep)(σout:ℝ)
    (inc:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
    (a lo hi:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Iin Scl:PathMatrix (Slot M) (Slot M)):PathMatrix (Slot M) (Slot M):=
  let R:=actualStationaryScalarAveragedRBank inc Rout B.located.Ustar cutC s.L a keepR
  let J:=actualOldStationaryScalarAveragedJBank432 gaugeOut σout B.located.Ustar cutC s.L a keepJ
  let log:=actualOrdinaryCompressionLogPath s B cutC lo hi keepLog
  let uf:ℂ:=(actualStationaryMeasuredUf inc Rout:ℂ)
  addPath (actualStationaryPositiveScalarPath432 R J log Scl uf) (scalePath (-1) Iin)

/-- Decode each scalar term before the signed read. Scl has its
own raw coarse link/test roster; contour reads come from the
actual common fixed complete contour label, not a different z. -/
def actualOldOrdinaryCumulativeScalarReads432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutC:Paper.Lattice M)(gaugeOut:List ActualOrdinaryHistoryStep)(σout:ℝ)
    (inc:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
    (a lo hi:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Iin Scl:PathMatrix (Slot M) (Slot M))
    (rUs:ActualStationaryLink M→List Read)
    (rI:∀i j,Iin.Path i j→List Read)
    (rCl:∀i j,Scl.Path i j→List Read)
    (i j:Slot M)
    (p:(actualOldOrdinaryCumulativeScalarComplete432 s B cutC gaugeOut σout
      inc Rout a lo hi keepR keepJ keepLog Iin Scl).Path i j)):List Read:=
  match p with
  | .inl (.inl (.inl (.inl k)))=>actualStationaryScalarHRead inc keepR rUs k.val
  | .inl (.inl (.inl (.inr k)))=>actualStationaryUnitHRead keepJ rUs k.val
  | .inl (.inl (.inr k))=>
      (B.contour.bank 0).reads k.val.val.1 k.val.val.1 k.val.val.2
  | .inl (.inr k)=>rCl i j k
  | .inr k=>rI i j k

end
end Step17Source.Occupied.Marked
