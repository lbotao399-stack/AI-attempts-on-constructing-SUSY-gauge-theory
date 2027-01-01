import ActualOldRegisteredAffineStructuralReads432
import B7ActualOldOptionalCurrentReadDispatcherFromSix432

/-! Original old copied affine read packet, lifted through the actual
selected windows. No numerical zero pruning. Means require the actual
own-window Gram and source, not the symmetric covariance inverse.
A frozen read is physical UF on an actually frozen link; it is not a
new active coordinate. All masks and complete negative tests are
retained by their original separate source packets. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851
noncomputable section
variable {N M:ℕ+}{J I Seed:Type}[Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(sites:Seed→Finset (NativeSite M.val))
  (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
variable (w:Windows J Col)

/-- Exact copied field has no active raw link at these reads.
Every true copied crossing reads its held coarse parent.
Frozen UF is retained at its actual physical key. Complete
Z indices are only genuine active coordinates of current L a. -/
def actualOldAffinePacketCurrent432(P:AP):Packet:=
  {raw:=P.frozen,
   held:=P.held∪actualOldCopiedActualCoarseRead432 (M:=M) step
     (P.copied∪actualOldAffineQbarCopiedReads432 T P),
   columns:=P.columns∪P.mean,
   z:=Finset.univ.filter fun i=>w.loc i∈P.columns}

/-- Primitive actual selected column: all potentially incident
selected rows, including full f and all active L columns.
This includes frozen contributions to f, not extra active draws. -/
def actualOldAffineWindowPrimitive432(q:Col):AP:=
  actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q

/-- Each requested inverse/mean column has its own fixed physical
window. Principal Gram entries need every column in that window,
and its source needs every corresponding primitive selected row.
Include q itself also if inactive. No recursive transitive inverse
or alteration of selected windows. The primitive fields only
contain numerical L/f/copy/frozen dependencies; this entire
column-source packet has explicitly empty z. Matrix-column
reads never manufacture standardized Gaussian coordinates. -/
def actualOldAffineColumnWindowRoster432(q:Col):Finset Col:=
  insert q ((Finset.univ.filter fun i:J=>w.loc i=q).biUnion w.patch)

def actualOldAffineColumnFullCurrent432(q:Col):Packet:=
  let Q:=actualOldAffineColumnWindowRoster432 w q
  let P:=actualOldAffinePacketBiUnion432 Q
    (actualOldAffineWindowPrimitive432 T cutC R sites r tree tc rsel)
  actualOldCurrentReadPacketUnion432
    { (actualOldAffinePacketCurrent432 T w P) with z:=∅ } {columns:=Q}

def actualOldAffineCurrentFullRead432(a:Row):Packet:=
  let P:=actualOldAffineCurrentRowRead432 T cutC R sites r tree tc rsel a
  let B:=actualOldAffinePacketCurrent432 T w P
  P.mean.toList.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w q)) B

def actualOldAffineMeanFullRead432(a:Row):Packet:=
  let P:=actualOldAffineMeanRowRead432 T cutC R sites r tree tc rsel a
  let B:=actualOldAffinePacketCurrent432 T w P
  P.mean.toList.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w q)) B

theorem actualOldAffineColumnFullCurrent_noZ432(q:Col):
    (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w q).z=∅:=by
  simp [actualOldAffineColumnFullCurrent432,actualOldCurrentReadPacketUnion432]

/-- Own-window actual mean depends on its own patch, not a
global inversion. Every actual w.patch i column is included in
the structural source for the physical mean at w.loc i. -/
theorem actualOldAffineOwnWindowRoster432(i:J)(q:Col)(hq:q∈w.patch i):
    q∈actualOldAffineColumnWindowRoster432 w (w.loc i):=by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hq⟩

end
end Step17Source.Occupied.Marked
