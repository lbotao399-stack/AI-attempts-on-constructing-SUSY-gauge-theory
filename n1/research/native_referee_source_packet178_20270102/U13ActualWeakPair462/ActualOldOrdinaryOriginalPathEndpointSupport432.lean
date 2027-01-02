import ActualOccupiedCountableColourPath432
import ActualOldOrdinaryOriginalStoredPath432
/-! True endpoint support of nonzero complete physical lifted
path blocks. Zero label branches are retained and never require
fictitious endpoint equality. Product/adjoint/series respect actual
integer lifts and genuine modular stored endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000
variable {N:ℕ}{I J K Read:Type}

def actualOldOrdinaryPathEndpointSupport432(A:ActualCountableColorPath I J Read)
    (x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N):Prop:=
    ∀i j p,A.coeff i j p≠0→∀μ,y j μ=x i μ+(A.lift i j p μ:ZMod N)

theorem actualOldOrdinaryPathEndpointOne432[DecidableEq I](x:I→Fin 4→ZMod N):
    actualOldOrdinaryPathEndpointSupport432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) x x:=by
  intro i j p hp μ
  have h:i=j:=by by_contra h;apply hp;simp [ActualCountableColorPath.one,h]
  subst j
  simp [ActualCountableColorPath.one]

theorem actualOldOrdinaryPathEndpointScale432(A:ActualCountableColorPath I J Read)(x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)
    (hA:actualOldOrdinaryPathEndpointSupport432 A x y)(c:ℂ):actualOldOrdinaryPathEndpointSupport432 (A.scale c) x y:=by
  intro i j p hp μ
  apply hA i j p _ μ
  intro h;apply hp;simp [ActualCountableColorPath.scale,h]

theorem actualOldOrdinaryPathEndpointAdd432(A B:ActualCountableColorPath I J Read)(x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)
    (hA:actualOldOrdinaryPathEndpointSupport432 A x y)(hB:actualOldOrdinaryPathEndpointSupport432 B x y):
    actualOldOrdinaryPathEndpointSupport432 (A.add B) x y:=by
  intro i j p hp μ
  cases p with
  | inl p=>exact hA i j p hp μ
  | inr p=>exact hB i j p hp μ

theorem actualOldOrdinaryPathEndpointMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)(z:K→Fin 4→ZMod N)
    (hA:actualOldOrdinaryPathEndpointSupport432 A x y)(hB:actualOldOrdinaryPathEndpointSupport432 B y z):
    actualOldOrdinaryPathEndpointSupport432 (A.mul B) x z:=by
  intro i k p hp μ
  have ha:A.coeff i p.1 p.2.1≠0:=by intro h;apply hp;simp [ActualCountableColorPath.mul,h]
  have hb:B.coeff p.1 k p.2.2≠0:=by intro h;apply hp;simp [ActualCountableColorPath.mul,h]
  have h₁:=hA i p.1 p.2.1 ha μ
  have h₂:=hB p.1 k p.2.2 hb μ
  rw [h₂,h₁]
  simp [ActualCountableColorPath.mul,Int.cast_add,add_assoc]

theorem actualOldOrdinaryPathEndpointAdj432(A:ActualCountableColorPath I J Read)(x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)
    (hA:actualOldOrdinaryPathEndpointSupport432 A x y):actualOldOrdinaryPathEndpointSupport432 A.adj y x:=by
  intro j i p hp μ
  have ha:A.coeff i j p≠0:=by intro h;apply hp;simp [ActualCountableColorPath.adj,h]
  rw [hA i j p ha μ]
  simp [ActualCountableColorPath.adj,Int.cast_neg]

theorem actualOldOrdinaryPathEndpointSeries432(A:ℕ→ActualCountableColorPath I J Read)(x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)
    (c:ℕ→ℂ)(hA:∀n,actualOldOrdinaryPathEndpointSupport432 (A n) x y):
    actualOldOrdinaryPathEndpointSupport432 (ActualCountableColorPath.series c A) x y:=by
  intro i j p hp μ
  apply hA p.1 i j p.2 _ μ
  intro h;apply hp;simp [ActualCountableColorPath.series,h]

theorem actualOldOrdinaryPathEndpointPow432[DecidableEq I](A:ActualCountableColorPath I I Read)(x:I→Fin 4→ZMod N)
    (hA:actualOldOrdinaryPathEndpointSupport432 A x x)(k:ℕ):actualOldOrdinaryPathEndpointSupport432 (A.pow k) x x:=by
  induction k with
  | zero=>exact actualOldOrdinaryPathEndpointOne432 x
  | succ k ih=>exact actualOldOrdinaryPathEndpointMul432 A (A.pow k) x x x hA ih

theorem actualOldOrdinaryPathEndpointCanonical432(A:ActualCountableColorPath I J Read)(x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)
    (hA:actualOldOrdinaryPathEndpointSupport432 A x y)(i:I)(j:J)(p:A.Path i j)(hp:A.coeff i j p≠0):
    actualOldOrdinaryOriginalRouteEnd432 N (x i) (canonicalRoute (A.lift i j p))=y j:=by
  funext μ
  rw [actualOldOrdinaryOriginalRouteNet432,canonicalRoute_net]
  exact (hA i j p hp μ).symm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointOne432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointScale432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointAdd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointMul432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointAdj432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointSeries432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointPow432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathEndpointCanonical432
