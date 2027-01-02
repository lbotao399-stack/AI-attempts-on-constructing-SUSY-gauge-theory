import ActualFirstRawTopNumberedNumeric432
import Step05ActualRawTopOriginalShortHullBox432

/-! Complete original combinatorial raw F occurrence roster
at a finite INTEGER lift cutoff. No numeric coefficient
detector, no torus endpoint quotient. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def actualFirstRawTopCubeKeep432(B:ℕ):Finset ActualOldTopCubeConvolutionKey432:=by
  classical
  exact ((Finset.univ:Finset(HistThree×Fin 4×Bool×ActualOldCubeCorrectionKey432)).product
    (rawTopShortHullBox432 B)).image
      (fun p=>⟨p.1.1,p.1.2.1,p.1.2.2.1,p.2,p.1.2.2.2⟩)

def actualFirstRawTopPhiKeep432(B:ℕ):Finset ActualOldTopPhiLeafKey432:=by
  classical
  exact ((Finset.univ:Finset(HistThree×Fin 4×Bool×HistTwo×Fin 4×Bool)).product
    (rawTopShortHullBox432 B)).image
      (fun p=>⟨p.1.1,p.1.2.1,p.1.2.2.1,p.2,
        p.1.2.2.2.1,p.1.2.2.2.2.1,p.1.2.2.2.2.2⟩)

/-- Every actual ordered two-split chain ticket index, not
just distinct path words. Original generated swap chain
depends solely on true integer lift and finite type. -/
def actualFirstRawTopRemainderKeep432(B:ℕ):Finset ActualOldTopRemainderKey432:=by
  classical
  exact (actualFirstRawTopCubeKeep432 B).image ActualOldTopRemainderKey432.cube∪
    (actualFirstRawTopPhiKeep432 B).biUnion (fun p=>
      (Finset.univ:Finset(Fin (actualOldTopChainTickets432
        (actualOldTopPhiLeafSwapChain432 p)).length)).image
          (ActualOldTopRemainderKey432.route p))

def actualFirstRawTopFKeep432(B:ℕ):Finset ActualOldTopKeptResidualKey432:=by
  classical
  let E:=actualFirstRawTopRemainderKeep432 B
  exact {ActualOldTopKeptResidualKey432.localQuartic}∪
    E.image ActualOldTopKeptResidualKey432.cross∪
      (E.product E).image (fun p=>ActualOldTopKeptResidualKey432.square p.1 p.2)

/-- Cube/route literal underlying integer read geometry.
Conservative full cube is retained though one word may need
only a subset. Complete original guard and selected own
support must be added before mask/hull selection. -/
def actualFirstRawTopRemainderLiftedReads432 (x:LiftVector):
    ActualOldTopRemainderKey432→Finset RawTopLiftedStored432
  | .cube q=>
    let p:=actualOldTopCubeConvolutionRoute432 q
    let y:=rawTopLiftedPathEnd432 x p
    let I:=actualOldTopCubeAxes432 q.I
    (rawTopLiftedStoredPath432 x p).toFinset∪actualRawTopLiftedCubeReads432 y (I 0) (I 1) (I 2)
  | .route q i=>
    let ticket:=actualOldTopRouteKeyTicket432 q i
    (rawTopLiftedStoredPath432 x ticket.p).toFinset∪
    (rawTopLiftedStoredPath432 x ticket.q).toFinset∪
    actualRawTopLiftedFaceReads432
      (rawTopLiftedPathEnd432 x (actualOldTopPhiLeafCanonical432 q))
      (orderedFaceAxis q.J' 0) (orderedFaceAxis q.J' 1)

def actualFirstRawTopFLiftedReads432(x:LiftVector)(J:HistTwo):
    ActualOldTopKeptResidualKey432→Finset RawTopLiftedStored432
  | .localQuartic=>actualRawTopLiftedFaceReads432 x (orderedFaceAxis J 0) (orderedFaceAxis J 1)
  | .cross q=>actualRawTopLiftedFaceReads432 x (orderedFaceAxis J 0) (orderedFaceAxis J 1)∪
      actualFirstRawTopRemainderLiftedReads432 x q
  | .square q p=>actualFirstRawTopRemainderLiftedReads432 x q∪
      actualFirstRawTopRemainderLiftedReads432 x p

/-- Physical full raw source keys, including every root,
all six planes, all original signed channels and structural
F labels. Existing genuine short/long selector is applied
to complete geometry, not manufactured from value=0. -/
variable {n:ℕ}[NeZero n]
abbrev ActualFirstRawTopFPhysicalKey432 (n:ℕ):=
  ActualFirstSignedChannel432×Site n×HistTwo×ActualOldTopKeptResidualKey432

def actualFirstRawTopFPhysicalKeep432(B:ℕ):Finset (ActualFirstRawTopFPhysicalKey432 n):=by
  classical
  exact Finset.univ.biUnion (fun h=>Finset.univ.biUnion (fun x=>Finset.univ.biUnion (fun I=>
    (actualFirstRawTopFKeep432 B).image (fun q=>(h,x,I,q)))))

end Step17Source.Occupied.Marked
