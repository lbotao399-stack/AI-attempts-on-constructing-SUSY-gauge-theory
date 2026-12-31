import B7ActualOldRHSXiNormalizedRecord432
import OriginalActualNativeFaceSelectorBall851

/-! Concrete deterministic first two geometric layers of
original p943 RHS repair. Proper site colors supplied by the
literal normalized record and actual original numbering.
Accepted centers and first allowed integer half-width are
computed, not independently supplied. Periodic exact stored
coordinate tests. Mathematical proofs and full ranked
subdivision remain separately source-level. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable (χ:Site n→ℕ)(C0 H:ℕ)

def actualOldRHSColorRoster432:List ℕ:=
  (Finset.univ.image χ).sort (·≤·)

/-- At same color no previously accepted neighbor within H;
positive proper separation ensures the simultaneously added
sites cannot conflict. Use exact actual torus metric. -/
def actualOldRHSAcceptColor432(A:Finset (Site n))(c:ℕ):Finset (Site n):=
  A∪(Finset.univ.filter fun x=>χ x=c∧∀y∈A,H<nativeSupDist x y)

def actualOldRHSCenters432:Finset (Site n):=
  (actualOldRHSColorRoster432 χ).foldl (actualOldRHSAcceptColor432 χ H) ∅

/-- True periodic one-axis distance; current original
n>2hr and earlier center neighborhood <1000H make this
exact same as comparing the local lifted endpoint residues
on any possible conflicting pair. -/
def actualOldRHSAxisDistance432(a b:ZMod n):ℕ:=
  min ((a-b).val) ((b-a).val)

def actualOldRHSEndpoint432(x:Site n)(i:Fin 4)(w:ℕ)(positive:Bool):ZMod n:=
  if positive then x i+w else x i-w

def actualOldRHSWidth432(j:ℕ):ℕ:=H+2*C0*(j+1)

def actualOldRHSWidthAllowed432
    (A:Finset (Site n))(width:Site n→ℕ)(x:Site n)(j:ℕ):Prop:=
  ∀z∈A,χ z<χ x→nativeSupDist x z≤1000*H→
    ∀i:Fin 4,∀s t:Bool,C0≤actualOldRHSAxisDistance432
      (actualOldRHSEndpoint432 x i (actualOldRHSWidth432 C0 H j) s)
      (actualOldRHSEndpoint432 z i (width z) t)

def actualOldRHSMaxEarlierCenters432:ℕ:=4001^4
def actualOldRHSWidthIndex432
    (A:Finset (Site n))(width:Site n→ℕ)(x:Site n):ℕ:=
  let J:Finset ℕ:=(Finset.range (16*actualOldRHSMaxEarlierCenters432+1)).filter
    (actualOldRHSWidthAllowed432 χ C0 H A width x)
  if h:J.Nonempty then J.min' h else 0

/-- Process all accepted centers of one color simultaneously;
they are separated by >1000H. Noncenter default is not an
assigned cube. True geometric source proves the minimum has
a feasible index; the totalized fallback is off that source. -/
def actualOldRHSAssignColorWidths432
    (A:Finset (Site n))(width:Site n→ℕ)(c:ℕ):Site n→ℕ:=
  fun x=>if x∈A∧χ x=c then actualOldRHSWidth432 C0 H
    (actualOldRHSWidthIndex432 χ C0 H A width x)
    else width x

def actualOldRHSCenterWidths432:Site n→ℕ:=
  (actualOldRHSColorRoster432 χ).foldl
    (actualOldRHSAssignColorWidths432 χ C0 H (actualOldRHSCenters432 χ H)) (fun _=>0)

/-- One concrete actual geometric initial parent cube for each
accepted center, not multiple same-geometry rank entries. -/
structure ActualOldRHSInitialCube432 where
  center:Site n
  halfwidth:ℕ

def actualOldRHSInitialCubes432:Finset (Site n×ℕ):=
  (actualOldRHSCenters432 χ H).image fun x=>(x,actualOldRHSCenterWidths432 χ C0 H x)

end
end Step17Source.Occupied.Marked
