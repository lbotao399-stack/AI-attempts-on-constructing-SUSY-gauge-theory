import ActualFirstHardFineWilsonTopNumericalRole432
import ActualFirstChildCoverProducer432

/-! Actual physical based C records with signed affine root
and literal incident-face good read halo. Every original lifted
label retained, with masks moved by same root translation.
Native source candidate; original chosen own support receipt
and exact physical guard needed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

abbrev ActualTopPhysicalFace432 (N:ℕ+) := Paper.Lattice N×Fin 4×Fin 4

/-- All original positive plaquettes incident on any actual
site of the own record support, complete even if test passes. -/
def actualTopPhysicalIncidentFaces432(X:Finset(Paper.Lattice N)):
    Finset(ActualTopPhysicalFace432 N):=by
  classical
  exact ((X.product (Finset.univ:Finset(Fin 4×Fin 4×Bool×Bool))).filter
    (fun p=>p.2.1<p.2.2.1)).image (fun p=>
      (p.1-(if p.2.2.2.1 then Paper.unitStep p.2.1 else 0)-
        (if p.2.2.2.2 then Paper.unitStep p.2.2.1 else 0),p.2.1,p.2.2.1))

def actualTopPhysicalFaceReads432(p:ActualTopPhysicalFace432 N):
    Finset(Paper.Lattice N×Fin 4):=
  {(p.1,p.2.1),(p.1+Paper.unitStep p.2.1,p.2.2),
    (p.1+Paper.unitStep p.2.2,p.2.1),(p.1,p.2.2)}

def actualTopFlagQueryReads432(X:Finset(Paper.Lattice N)):
    Finset(Paper.Lattice N×Fin 4):=
  (actualTopPhysicalIncidentFaces432 X).biUnion actualTopPhysicalFaceReads432

def actualTopPhysicalChord432(U:Paper.GaugeField N)(p:ActualTopPhysicalFace432 N):ℝ:=
  Real.sqrt (2-(Matrix.trace (Paper.plaquette U p.1 p.2.1 p.2.2).val).re)

def actualTopPhysicalGoodClosed432(U:Paper.GaugeField N)(t:ℝ)
    (X:Finset(Paper.Lattice N)):Prop:=
  ∀p∈actualTopPhysicalIncidentFaces432 X,actualTopPhysicalChord432 U p≤t
def actualTopPhysicalGoodOpen432(U:Paper.GaugeField N)(t:ℝ)
    (X:Finset(Paper.Lattice N)):Prop:=
  ∀p∈actualTopPhysicalIncidentFaces432 X,actualTopPhysicalChord432 U p<t

/-- Minimal literal path-vertex footprint. The original chosen
own support may contain extra whole structural hull; caller must
keep that original larger support rather than replacing it by this. -/
def actualTopPathVertexSupport432(root:Paper.Lattice N)
    (read:List(Paper.Lattice N×Fin 4)):Finset(Paper.Lattice N):=
  insert root (read.toFinset.biUnion fun e=>{e.1,e.1+Paper.unitStep e.2})

def actualTopPhysicalC3Reads432(r:ActualOrdinaryClassicalC3Record N)
    (X:Finset(Paper.Lattice N)):Finset(Paper.Lattice N×Fin 4):=
  (actualClassicalC3ReadList r).toFinset∪actualTopFlagQueryReads432 X
def actualTopPhysicalC4Reads432(r:ActualOrdinaryClassicalC4Record N)
    (X:Finset(Paper.Lattice N)):Finset(Paper.Lattice N×Fin 4):=
  (actualClassicalC4ReadList r).toFinset∪actualTopFlagQueryReads432 X

/-- Shift the generated child C record's output physical root
at the actual pre-H root convention, not a second H average.
Only use when k.1.1 is a pre-H physical record root; a label
already reindexed to the true affine signed field is not shifted again. -/
variable (step:ActualOrdinaryHistoryStep)(mesh:ActualFirstChildMeshFamily432 step)
variable (row:ActualOrdinaryRowConstants)(cutC:Paper.Lattice N)
def actualFirstPhysicalChildC3Record432
    (k:ActualClassicalC3CoverKey432 N×ActualStationaryHChannel):
    ActualOrdinaryClassicalC3Record N:=
  {actualFirstChildPrior3FromMesh432 step mesh row k with
    root:=actualFirstSignedMidSiteAt432 N k.2 (cutC+1) k.1.1}
def actualFirstPhysicalChildC4Record432
    (k:ActualClassicalC4CoverKey432 N×ActualStationaryHChannel):
    ActualOrdinaryClassicalC4Record N:=
  {actualFirstChildPrior4FromMesh432 step mesh row k with
    root:=actualFirstSignedMidSiteAt432 N k.2 (cutC+1) k.1.1}

/-- Finite truncation of all true pre-H raw root, integer
relative lifts, positive planes and actual signs. No nonzero
filter; all original length/shape selected keep separate. -/
def actualTopC3StructuralKeep432 (N:ℕ+)(B:ℕ):
    Finset (ActualClassicalC3CoverKey432 N×ActualStationaryHChannel):=by
  classical
  exact (Finset.univ : Finset(Paper.Lattice N×(Fin 2→Fin 4→Fin(2*B+1))×
      (Fin 3→ActualStationaryPlane)×ActualStationaryHChannel)).image
    (fun k=>((k.1,(fun i=>boundedLiftVector B (k.2.1 i)),k.2.2.1),k.2.2.2))
def actualTopC4StructuralKeep432 (N:ℕ+)(B:ℕ):
    Finset (ActualClassicalC4CoverKey432 N×ActualStationaryHChannel):=by
  classical
  exact (Finset.univ : Finset(Paper.Lattice N×(Fin 3→Fin 4→Fin(2*B+1))×
      (Fin 4→ActualStationaryPlane)×Fin 3×ActualStationaryHChannel)).image
    (fun k=>((k.1,(fun i=>boundedLiftVector B (k.2.1 i)),k.2.2.1,k.2.2.2.1),k.2.2.2.2))

end Step17Source.Occupied.Marked
