import ActualOldSingleGridGaugeHistory432
import ActualPhysicalRowMatrixRegistration432
import ActualOrdinaryCumulativeHeldPhysical432
import ActualFirstVariableSameXBank432

/-! Original single-grid first chronological occupied source.
Use the true N-grid held chart, never the doubled fine 2N-grid.
Microscopic P is the literal bare overlap sign path (not the
cumulative gauge-transported free-band path evaluated at hs=[]).
Incoming stationary graph B=I initially; only outgoing Gout is
newly frozen by the actual old stationary fit, still a named
source receipt. Same physical clipped X in both S and compression
P0, separately repaired Vstar in incoming P1 only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Literal old generated physical row bank for every ordinary
step. Its first call is hs=[] with s=Δ,a=b=1,R=0. Same physical
raw/copy/held predictor fields, not external ℓ/M/N matrices. -/
def actualOldRegisteredOrdinaryInput432
    (hs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ):=
  registeredOrdinaryInput (actualOldDiagonalHistory432 hs) step c v U Ubar W Q R

end Step17Source.Occupied.HardTwo

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

/-- Actual first OLD physical primitives, all reading the same
single-grid chart A. Subsequent ordinary steps use nonempty hs and
ActualOrdinaryHeldPhysicalCoordinates.sameXAll. Gout is actual
stationary output at this first old step, not the compound target
hard-two Gout nor an arbitrary new numerical fit. -/
def actualOldFirstHeldSameXAll432
    (s:ActualSmoothOccupiedStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readX readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (Gout:ActualOrdinaryStationaryData M)(wave:ℂ)(z:A.used→ℝ):
    ActualOrdinaryCumulativeHeldBundle N M Read:=
  let p:=A.located s cutC U gf gc CF CC fitF fitC aF aC d0 χ forest z
  let rX:=readX ∘ actualCenteredFineRead N s.L A.cut
  let rVs:=readVs ∘ actualCenteredFineRead N s.L A.cut
  let rC:=readC ∘ actualCenteredCoarseRead M cutC
  let g1:=Gout.bank p.Ustar p.cutC rC s.L a
  let W:=actualFirstVariableSharpWickDistinctP1 s.L s.m s.positive p.X p.Vstar p.Ustar
    p.cutX p.cutC η K a rX rVs rC wave
  let D:=actualFirstVariableGraph s.L s.m s.positive p.X p.Ustar
    p.cutX p.cutC η K a rX rC g1 wave
  let L:=actualFirstVariableContour s.L s.m s.positive p.X p.Ustar
    p.cutX p.cutC η K a rX rC wave
  let L0:=actualFirstVariableContour s.L s.m s.positive (fun _=>1) (fun _=>1)
    p.cutX p.cutC η K a rX rC 0
  ⟨A.rawFine z,p,W,D,L,L0,fun _=>Equiv.refl _⟩

/-- The owner's actual used-coordinate precision is the SAME
principal covariance inverse as every primitive row above. No
separate raw/current Gaussian law has been inserted. -/
theorem actualOldFirstHeldQSource432 (hC:(A.w.cov A.rows).PosDef):
    let C:=(actualUsedCoordinateWindow A.w A.used).cov A.rows
    C.PosDef ∧ A.Q.PosDef ∧ (A.y•A.Q)*C=1:=
  A.Q_source hC

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFirstHeldQSource432
