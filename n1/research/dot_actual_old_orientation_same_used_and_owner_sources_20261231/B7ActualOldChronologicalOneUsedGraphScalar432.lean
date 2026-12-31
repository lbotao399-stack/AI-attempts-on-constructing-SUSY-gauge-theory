import B7ActualOldChronologicalOneUsedStage432
import ActualOldCumulativeGraphScalarHeldFamily432

/-! Literal original OLD one-used graph and closed scalar family.
One measured chronological state gives all previous and next
scalar metrics, prior R/G, actual held rows and current trial-flat
bundle. Current raw Scl retains actual full nonlinear raw law
and its own structural label/read identity. No separate fit,
hard2 metric, or second scalar normalization. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable {N M:ℕ+}{Read J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
local notation "Tree" => actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)

variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChart432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy
section Occupied
variable {FineCell CoarseCell:Type}
variable (gf:Site N.val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(Used→ℝ)→FineCell→Site N.val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (ω:ℂ)


local notation "B" => actualOldChronologicalOneUsedOccupied432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω
local notation "m" => S.source.measured
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948

variable (idG:ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) 0)
variable (keepG:∀i j,Finset ((B 0).graph.Path i j))

def actualOldChronologicalOneUsedGraph432:ActualHeldPathFamily (Used→ℝ) (Slot M) (Slot M):=
  actualOldCumulativeGraphHeldFamily432 B 0 C.cutC idG keepG

variable (keepRi:Finset (ActualFirstStationaryScalarRootKey m.incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey m.incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (keepLog:∀z,Finset (ActualOrdinaryCompressionLogKey (B z)))
variable (Scl:(Used→ℝ)→PathMatrix (Slot M) (Slot M))
variable (rCl:∀z i j,(Scl z).Path i j→List Read)
local notation "rX" => fun (_:Used→ℝ)=>C.spinReadX
local notation "rUs" => fun (_:Used→ℝ)=>C.spinReadC

def actualOldChronologicalOneUsedClosedScalar432 (z:Used→ℝ):
    PathMatrix (Slot M) (Slot M):=
  actualOldCumulativeScalarSelectedBank432 B C.spinStep C.cutF C.cutC C.gaugeHs m.gaugeOut
    m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
    keepRi keepJi keepRo keepJo keepLog Scl z

variable (idS:ActualOldScalarHeldLabelIdentity432 B 0 C.spinStep C.cutF C.cutC C.gaugeHs
  m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl)

def actualOldChronologicalOneUsedScalarFamily432:ActualHeldPathFamily (Used→ℝ) (Slot M) (Slot M):=
  actualOldCumulativeScalarHeldFamily432 B 0 C.spinStep C.cutF C.cutC C.gaugeHs m.gaugeOut
    m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
    keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl idS

end Occupied
end Step17Source.Occupied.Marked
