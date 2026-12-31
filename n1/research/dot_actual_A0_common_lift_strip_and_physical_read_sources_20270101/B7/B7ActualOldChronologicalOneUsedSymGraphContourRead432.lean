import B7ActualOldChronologicalOneUsedSymHeldIncomingRead432
import ActualOldHistorySymLiteralGraphShapeRead432
import ActualOldHistorySymLiteralTrialFlatContourRead432
import B7ActualOldHistorySymFiniteSelectedWickRead432
import ActualOldHistorySymmetricHeldFromRHS432
import ActualOrdinaryCumulativeHeldPhysical432

/-! Exact measured old symmetric graph and relative contour read
identity on the same one-Used raw chart; no independently
chosen graph family or flat contour. Scalar R/J/Scl and their
own true physical labels remain separate. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Read J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "Tree"=>actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used"=>actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A"=>actualOldChronologicalOneUsedChartTotal432 S V T v cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy
variable (Vs:(Used→ℝ)→Config N.val)(Us:Config M.val)
variable (d0:ℝ)(χ:ℝ→ℝ)(readVs:(Paper.Lattice N×Fin 4)→List Read)(ω:ℂ)
local notation "Gin"=>actualOldMeasuredPhysicalStationaryCopy432 C.Gin
local notation "Gout"=>actualOldMeasuredPhysicalStationaryCopy432
  (S.source.measured.template.measuredGraphData S.source.measured.incOut)

local notation "B"=>actualOldChronologicalOneUsedSymBundle432 S V T v cut sites r Sraw Zreads
  UF dchart cfrozen χfrozen unused y hy Vs Us d0 χ readVs ω
local notation "rX"=>C.readX ∘ actualCenteredFineRead N C.spinStep.L C.cutF
local notation "rVs"=>readVs ∘ actualCenteredFineRead N C.spinStep.L C.cutF
local notation "rC"=>C.readC ∘ actualCenteredCoarseRead M C.cutC
local notation "g0" z=>Gin.incomingBank C.spinStep (B z).located.X (B z).located.cutX rX C.a

variable (agree:(Used→ℝ)→Read→Prop)
variable (hX:∀z e,(∀b∈rX e,agree z b)→(B 0).located.X e=(B z).located.X e)
variable (hVs:∀z e,(∀b∈rVs e,agree z b)→(B 0).located.Vstar e=(B z).located.Vstar e)
variable (hUs:∀z e,(∀b∈rC e,agree z b)→(B 0).located.Ustar e=(B z).located.Ustar e)
local notation "hGin" z=>Gin.incomingRead C.spinStep (B 0).located.X (B z).located.X
  (B 0).located.cutX rX C.a (hX z)


local notation "g1" z=>Gout.bank (B z).located.Ustar (B z).located.cutC rC C.spinStep.L C.a
local notation "hGout" z=>Gout.bankRead (B 0).located.Ustar (B z).located.Ustar
  (B 0).located.cutC rC C.spinStep.L C.a (hUs z)

/-- Actual symmetric output graph path identity, with both
measured degree banks from the same chronological state. -/
def actualOldChronologicalOneUsedSymGraphRead432(z:Used→ℝ):
    ActualCountablePathReadAgreement432 (B 0).graph (B z).graph (agree z):=
  actualOldHistorySymActualGraphRead432 C.spinHs C.spinStep
    (B 0).located.X (B z).located.X (B 0).located.Ustar (B z).located.Ustar
    (B 0).located.cutX (B 0).located.cutC C.η C.K C.a rX rC
    (hX z) (hUs z) (g0 0) (g0 z) (g1 0) (g1 z) (hGin z) (hGout z) ω

local notation "RG"=>actualOldChronologicalOneUsedSymGraphRead432 S V T v cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy Vs Us d0 χ readVs ω
  agree hX hUs

def actualOldChronologicalOneUsedSymGraphIdentity432:
    ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) 0 where
  shape z:=(RG z).shape
  lift z i j p:=((RG z).sameLift i j p).symm
  reads z i j p:=((RG z).sameReads i j p).symm
  weight z i j p:=((RG z).sameWeight i j p).symm

/-- Actual raw root contour label, same structural branch as
the corrected selected compression log. -/
def actualOldChronologicalOneUsedSymContourRead432(z:Used→ℝ):
    ActualRootContourReadAgreement432 (B 0).contour (B z).contour (agree z):=
  actualOldHistorySymActualContourRead432 C.spinHs C.spinStep
    (B 0).located.X (B z).located.X (B 0).located.Ustar (B z).located.Ustar
    (B 0).located.cutX (B 0).located.cutC C.η C.K C.a rX rC
    (g0 0) (g0 z) (hX z) (hUs z) (hGin z) ω

local notation "CL"=>actualOldChronologicalOneUsedSymContourRead432 S V T v cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy Vs Us d0 χ readVs ω
  agree hX hUs

/-- The literal same trial wave flat baseline is paired only
once. Such a selected contour-root coefficient agrees if all
its actual raw reads agree; not a numerical equality of all
selected path coefficients at different raw completions. -/
theorem actualOldChronologicalOneUsedSymRootLogReadEq432(z:Used→ℝ)
    (lo hi:ℝ)(i:SpinCompression N M)(p:((B 0).contour.bank 0).Path i i)
    (hp:∀e∈((B 0).contour.bank 0).reads i i p,agree z e):
    (B 0).rootLog lo hi i p=(B z).rootLog lo hi i ((CL z).atZero.shape i i p):=
  actualOldHistorySymTrialRootLogDifferenceReadEq432 C.spinHs C.spinStep
    (B 0).located.X (B z).located.X (B 0).located.Ustar (B z).located.Ustar
    (B 0).located.cutX (B 0).located.cutC C.η C.K C.a rX rC
    (g0 0) (g0 z) (hX z) (hUs z) (hGin z) ω lo hi i p hp

end
end Step17Source.Occupied.Marked
