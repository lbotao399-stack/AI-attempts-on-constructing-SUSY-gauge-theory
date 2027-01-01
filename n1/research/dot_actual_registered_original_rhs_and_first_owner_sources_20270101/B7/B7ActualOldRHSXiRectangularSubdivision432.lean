import B7ActualOldRHSXiCenterCube432

/-! Concrete finite torus rectangular subdivision of original
p943–944. Integer endpoints, actual doubled midpoint reads;
coordinate generation is a finite exact enumeration, not a
numerical discretization. Keep all competitor endpoint cuts
before least-rank selection. Proof of conforming closure and
width bounds is in the companion mathematical source; no replay. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : NeZero (2*n):=⟨by have hn:=NeZero.ne n;omega⟩

structure ActualOldRHSRectangle432(n:ℕ) where
  lo:Site n
  width:Fin 4→ℕ
  deriving DecidableEq

local notation "Rect"=>ActualOldRHSRectangle432 n

def actualOldRHSRectFree432(P:Rect):Finset (Fin 4):=
  Finset.univ.filter fun i=>0<P.width i
def actualOldRHSRectRank432(P:Rect):ℕ:=(actualOldRHSRectFree432 P).card

def actualOldRHSRectCoordinates432(P:Rect)(x:Site n):Fin 4→ℕ:=
  fun i=>(x i-P.lo i).val

def actualOldRHSRectInside432(P:Rect)(x:Site n):Prop:=
  ∀i,actualOldRHSRectCoordinates432 P x i≤P.width i

def actualOldRHSRectSites432(P:Rect):Finset (Site n):=
  Finset.univ.filter (actualOldRHSRectInside432 P)

def actualOldRHSRectIntersects432(P Q:Rect):Prop:=
  (actualOldRHSRectSites432 P∩actualOldRHSRectSites432 Q).Nonempty

def actualOldRHSRectCoplanar432(P Q:Rect):Prop:=
  actualOldRHSRectFree432 P=actualOldRHSRectFree432 Q∧
  ∀i,P.width i=0→P.lo i=Q.lo i

def actualOldRHSRectRelativeInside432(P:Rect)(x:Site (2*n)):Prop:=
  ∀i,let a:ℕ:=(x i-(2*(P.lo i).val:ZMod (2*n))).val
     if P.width i=0 then a=0 else 0<a∧a<2*P.width i

/-- Literal doubled midpoint of closed true periodic rectangle.
For integer endpoints it is a genuine doubled-lattice point. -/
def actualOldRHSRectMidpoint432(P:Rect):Site (2*n):=
  fun i=>(2*(P.lo i).val+P.width i:ZMod (2*n))

def actualOldRHSRectEndpoint432(P:Rect)(i:Fin 4)(upper:Bool):ZMod n:=
  if upper then P.lo i+P.width i else P.lo i

/-- Keep every competitor endpoint (including fixed-axis face
coordinates) in own interval. Endpoints are lifted relative
to the actual P.lo across the torus seam. -/
def actualOldRHSRectCuts432(parents:Finset Rect)(P:Rect)(i:Fin 4):Finset ℕ:=
  {0,P.width i}∪(((parents.filter (actualOldRHSRectIntersects432 P)).biUnion fun Q=>
    (Finset.univ:Finset Bool).image fun b=>(actualOldRHSRectEndpoint432 Q i b-P.lo i).val).filter
      fun k=>k≤P.width i)

def actualOldRHSConsecutive432(Cuts:Finset ℕ)(a b:ℕ):Prop:=
  a∈Cuts∧b∈Cuts∧a<b∧¬∃j∈Cuts,a<j∧j<b

variable (H:ℕ)
local notation "Digits"=>Fin 4→Fin (4*H+1)

def actualOldRHSRectPiece432(P:Rect)(a b:Digits):Rect where
  lo:=fun i=>P.lo i+(a i).val
  width:=fun i=>(b i).val-(a i).val

def actualOldRHSRectPieceValid432(parents:Finset Rect)(P:Rect)(a b:Digits):Prop:=
  ∀i,if P.width i=0 then (a i).val=0∧(b i).val=0
    else actualOldRHSConsecutive432 (actualOldRHSRectCuts432 parents P i) (a i).val (b i).val

def actualOldRHSCandidatePieces432(parents:Finset Rect)(P:Rect):Finset Rect:=
  ((Finset.univ:Finset (Digits×Digits)).filter fun ab=>
    actualOldRHSRectPieceValid432 H parents P ab.1 ab.2).image
      fun ab=>actualOldRHSRectPiece432 H P ab.1 ab.2

/-- The true fixed injective numbering of finite site-color
sets is retained by the actual physical history. -/
variable (χ:Site n→ℕ)(rank:Finset ℕ→ℕ)

def actualOldRHSParentRank432(P:Rect):ℕ:=rank ((actualOldRHSRectSites432 P).image χ)

def actualOldRHSRetainPiece432(parents:Finset Rect)(P B:Rect):Prop:=
  ∀Q∈parents,actualOldRHSRectCoplanar432 P Q→
    actualOldRHSRectRelativeInside432 Q (actualOldRHSRectMidpoint432 B)→
    actualOldRHSParentRank432 χ rank P≤actualOldRHSParentRank432 χ rank Q

def actualOldRHSRetainedPieces432(parents:Finset Rect):Finset Rect:=
  parents.biUnion fun P=>(actualOldRHSCandidatePieces432 H parents P).filter
    (actualOldRHSRetainPiece432 χ rank parents P)

def actualOldRHSRectFacet432(P:Rect)(i:Fin 4)(upper:Bool):Rect where
  lo:=fun j=>if j=i then actualOldRHSRectEndpoint432 P i upper else P.lo j
  width:=fun j=>if j=i then 0 else P.width j

def actualOldRHSRectFacets432(P:Rect):Finset Rect:=
  ((actualOldRHSRectFree432 P).product Finset.univ).image fun ib=>
    actualOldRHSRectFacet432 P ib.1 ib.2

def actualOldRHSSubdivision432:ℕ→Finset Rect→Finset Rect
  | 0,_=>∅
  | k+1,parents=>
    let B:=actualOldRHSRetainedPieces432 H χ rank parents
    B ∪ actualOldRHSSubdivision432 k (B.biUnion actualOldRHSRectFacets432)

/-- Initial cubes from the same actual color sample; the
descending ranks 4,3,2,1,0 use exactly five passes. -/
def actualOldRHSInitialRectangles432(C0:ℕ):Finset Rect:=
  (actualOldRHSInitialCubes432 χ C0 H).image fun x=>
    ⟨fun i=>x.1 i-x.2,fun _=>2*x.2⟩

def actualOldRHSPhysicalCells432(C0:ℕ):Finset Rect:=
  actualOldRHSSubdivision432 H χ rank 5 (actualOldRHSInitialRectangles432 H χ C0)

end
end Step17Source.Occupied.Marked
