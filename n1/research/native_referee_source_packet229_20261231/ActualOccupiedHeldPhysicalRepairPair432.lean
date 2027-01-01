import ActualOccupiedPhysicalWickPrimitiveBank432
import OriginalActualRepairReferenceCell851
import ActualOwnerOriginalHeldHaar432

/-! Original Integrand §1 actual TWO clipping arguments. Given the
literal held raw field and fixed actual instruction cell/fit records,
construct Vstar/Ustar by the same repair law and Haar frames; then
use independent auxiliary fixed tree paths on Vstar and on RAW V.
Only the latter gives S. No change of physical gauge weight or W
measure. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeSignedRootedPredictor851
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Exact Haar site-frame conjugation, selected finite cell repair,
undo. Supplied fits are the actual ordered finite-net boundary tests
of the literal instruction record; no independent local repair copy. -/
def actualOccupiedReferenceField {Cell:Type}
    (U:Config n)(siteFrame:Site n→SU2)
    (cells:CellComplex (n:=n)(Cell:=Cell))(a:ℝ)
    (selectedFits:Cell→Site n→SU2):Config n:=
  gaugeFrame (fun x=>(siteFrame x)⁻¹)
    (repairedReference cells (gaugeFrame siteFrame U) a selectedFits)

/-- One genuine auxiliary root→site path record. A root path is
empty; the fine root is the actual centered native parent node.
The frame used by repairedFine is the inverse transport to undo
the fixed rooted tree gauge. -/
structure ActualAuxiliaryForestPaths (n:ℕ) where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath:∀x,root x=x→route x=[]
  bound:ℕ
  length_bound:∀x,(route x).length≤bound

def actualAuxiliaryUndoFrame (U:Config n)(F:ActualAuxiliaryForestPaths n)(x:Site n):SU2:=
  (signedTransport U (F.root x) (F.route x))⁻¹

theorem actualAuxiliaryUndoFrame_root (U:Config n)(F:ActualAuxiliaryForestPaths n)
    (x:Site n)(hx:F.root x=x):
    actualAuxiliaryUndoFrame U F x=1:=by
  simp [actualAuxiliaryUndoFrame,F.rootPath x hx,signedTransport]

structure ActualHeldNativePair (n m:ℕ)[NeZero n][NeZero m] where
  Vstar:Config n
  Ustar:Config m
  Vf:Config n
  Vcolumn:Config n

def actualHeldNativeRepairPair {FineCell CoarseCell:Type}
    (L:ℕ)(V:Config n)(U:Config m)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (fitF:FineCell→Site n→SU2)(fitC:CoarseCell→Site m→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths n):
    ActualHeldNativePair n m:=
  let Vs:=actualOccupiedReferenceField V gf CF aF fitF
  let Us:=actualOccupiedReferenceField U gc CC aC fitC
  ⟨Vs,Us,repairedFine L Us Vs (actualAuxiliaryUndoFrame Vs forest) d0 χ,
    repairedFine L Us V (actualAuxiliaryUndoFrame V forest) d0 χ⟩

/-- Actual native field read back to the author physical lattice;
the exact group inverse reindex uses ownerLink, not a new SU2 chart. -/
def actualNativeFieldToPaper (N:ℕ+)(cut:Paper.Lattice N)(V:Config N.val):
    Paper.GaugeField N:=
  fun e=>HeldHaar.ownerLink (V ((siteEquiv N cut).symm e.1,e.2))

theorem actualNativeFieldToPaper_reindex (N:ℕ+)(cut:Paper.Lattice N)(V:Config N.val):
    sourceConfig N cut (actualNativeFieldToPaper N cut V)=V:=by
  funext e
  simp [sourceConfig,actualNativeFieldToPaper,
    show ∀v:SU2,sourceLink (HeldHaar.ownerLink v)=v from HeldHaar.ownerSourceMulEquiv.right_inv]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAuxiliaryUndoFrame_root
#print axioms Step17Source.Occupied.Marked.actualNativeFieldToPaper_reindex
