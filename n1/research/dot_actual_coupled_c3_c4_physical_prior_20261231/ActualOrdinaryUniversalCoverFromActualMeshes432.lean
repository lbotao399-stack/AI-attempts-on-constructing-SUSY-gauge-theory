import ActualStationaryC3C4PriorFromUniversalCover432
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open Filter
open scoped BigOperators Topology

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Actual admitted ordinary mesh family at one fixed physical
step. Same true lifted predictor sample geometry is used across
all meshes; period-specific root tree is the actual compatible
reference. True admitted-period and same-root certificates
are separate from the data constructor and needed for source
proof. No arbitrary sequence of fitted rows. -/
structure ActualOrdinaryCoverMeshFamily432 (step:ActualOrdinaryHistoryStep) (I:Type) where
  fine:ℕ→ℕ+
  coarse:ℕ→ℕ+
  scale:∀i,(fine i).val=step.L*(coarse i).val
  grows:Tendsto (fun i=>(coarse i).val) atTop atTop
  cutF:∀i,Paper.Lattice (fine i)
  cutC:∀i,Paper.Lattice (coarse i)
  lift:I→LiftVector
  root:I
  order:∀i,Paper.Lattice (coarse i)→FrameOrder
  sampleCover:∀d:ActualFirstVariableOffsetChoice step.L step.J,
    ∃x:I,lift x=actualFirstVariableOffset step.L step.J d
  rootLift:lift root=0
  tree:∀i,ActualStationaryPaperTree (fine i)

def actualOrdinaryCoverMeshData432 (step:ActualOrdinaryHistoryStep)
    (S:ActualOrdinaryCoverMeshFamily432 step I)(i:ℕ):
    ActualOrdinaryStationaryPredictorData (S.fine i) (S.coarse i) step.L step.J I:=
  actualOrdinaryPredictorDataFromPatches step (S.scale i) (S.cutC i)
    S.lift S.root (S.order i) S.sampleCover

/-- The complete ACTUAL anchored finite cubic coefficient for
physical input/previous-cover C3 array on the true mesh.
No independently varied previous coefficients. -/
def actualOrdinaryC3MeshRead432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3)(i:ℕ):ℝ:=
  actualOrdinaryC3AnchoredMesh432 gaugeHs step row (actualOrdinaryCoverMeshData432 step S i)
    (S.cutF i) (S.tree i) (actualClassicalC3NextPrior432 (M:=S.fine i) old3)
    (fun j μ=>(z j μ:ZMod (S.coarse i).val)) a c

/-- The complete ACTUAL anchored finite quartic coefficient with
the true fresh output C3 quartic subtraction. The same old and
fresh universal banks are used on all admitted meshes. -/
def actualOrdinaryC4MeshRead432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (old4:(Fin 3→Fin 4→ℤ)→(Fin 4→ActualStationaryPlane)→(Fin 4→Fin 3)→ℝ)
    (new3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3)(i:ℕ):ℝ:=
  actualOrdinaryC4AnchoredMesh432 gaugeHs step row (actualOrdinaryCoverMeshData432 step S i)
    (S.cutF i) (S.tree i)
    (actualClassicalC3NextPrior432 (M:=S.fine i) old3)
    (actualClassicalC4NextPrior432 (M:=S.fine i) old4)
    (actualClassicalC3NextPrior432 (M:=S.coarse i) new3)
    (fun j μ=>(z j μ:ZMod (S.coarse i).val)) a c

/-- Actual universal coefficient recovered from arbitrarily large
admitted meshes AFTER proving exact absolute periodization of
the established original pre-period cover source. limUnder
alone has no convergence content and is not used as a
replacement for that source theorem. -/
def actualOrdinaryC3RecoveredCover432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3):ℝ:=
  limUnder atTop (actualOrdinaryC3MeshRead432 gaugeHs step row S old3 z a c)

def actualOrdinaryC4RecoveredCover432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (old4:(Fin 3→Fin 4→ℤ)→(Fin 4→ActualStationaryPlane)→(Fin 4→Fin 3)→ℝ)
    (new3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3):ℝ:=
  limUnder atTop (actualOrdinaryC4MeshRead432 gaugeHs step row S old3 old4 new3 z a c)

/-- Actual sequential new C3 bank for a requested admitted output
period M. The same established universal lifted coefficient is
used for every target period. -/
def actualOrdinaryC3ChildBankFromMeshes432 {M:ℕ+}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ):
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record M:=
  actualStationaryC3PriorFromCover432 (actualOrdinaryC3RecoveredCover432 gaugeHs step row S old3)

/-- Actual sequential C4 bank. In its finite residual read the
NEW C3 is exactly the preceding actual recovered/lifted C3,
not an independent argument/fit. True absolute periodization
and exact lift proof remain necessary upstream. -/
def actualOrdinaryC4ChildBankFromMeshes432 {M:ℕ+}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (old4:(Fin 3→Fin 4→ℤ)→(Fin 4→ActualStationaryPlane)→(Fin 4→Fin 3)→ℝ):
    ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record M:=
  let new3:=actualStationaryC3LiftedCover432
    (actualOrdinaryC3RecoveredCover432 gaugeHs step row S old3)
  actualStationaryC4PriorFromCover432
    (actualOrdinaryC4RecoveredCover432 gaugeHs step row S old3 old4 new3)

end Step17Source.Occupied.Marked
