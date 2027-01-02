import ActualOldOrdinaryOriginalCompressionSupport432
import ActualOldOrdinaryOriginalGroupedAdjointComplete432
/-! Packages the true original rate-indexed paired path bank
and its exact structural proofs. Operations are the literal
old add/scale/mul/adj constructors, not a replacement kernel.
Physical signed endpoint, scalar flat coefficient and actual
one-extra-route rate reserve are preserved. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
variable {N:ℕ}{I J K Read:Type}

structure ActualOldOrdinaryOriginalRatePair432
    (x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)(Read:Type) where
  raw:ℝ→ActualCountableColorPath I J Read
  flat:ℝ→ActualCountableColorPath I J Read
  shape:∀a,ActualOldOrdinaryOriginalShape432 (raw a) (flat a)
  rawReserve:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (raw a) (raw (2*a))
  flatReserve:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (flat a) (flat (2*a))
  rawEnd:∀a,actualOldOrdinaryPathEndpointSupport432 (raw a) x y
  flatEnd:∀a,actualOldOrdinaryPathEndpointSupport432 (flat a) x y
  flatScalar:∀a,actualOldOrdinaryOriginalFlatPathScalar432 (flat a)

namespace ActualOldOrdinaryOriginalRatePair432
variable {x:I→Fin 4→ZMod N}{y:J→Fin 4→ZMod N}{z:K→Fin 4→ZMod N}
def one [DecidableEq I](x:I→Fin 4→ZMod N)(Read:Type):ActualOldOrdinaryOriginalRatePair432 x x Read where
  raw _:=ActualCountableColorPath.one
  flat _:=ActualCountableColorPath.one
  shape _:=ActualOldOrdinaryOriginalShape432.refl _
  rawReserve a _:=ActualOldOrdinaryOriginalPathReserve432.one a
  flatReserve a _:=ActualOldOrdinaryOriginalPathReserve432.one a
  rawEnd _:=actualOldOrdinaryPathEndpointOne432 x
  flatEnd _:=actualOldOrdinaryPathEndpointOne432 x
  flatScalar _:=actualOldOrdinaryOriginalFlatPathOne432

def add(A B:ActualOldOrdinaryOriginalRatePair432 x y Read):ActualOldOrdinaryOriginalRatePair432 x y Read where
  raw a:=(A.raw a).add (B.raw a)
  flat a:=(A.flat a).add (B.flat a)
  shape a:=(A.shape a).add (B.shape a)
  rawReserve a ha:=(A.rawReserve a ha).add (B.rawReserve a ha)
  flatReserve a ha:=(A.flatReserve a ha).add (B.flatReserve a ha)
  rawEnd a:=actualOldOrdinaryPathEndpointAdd432 _ _ x y (A.rawEnd a) (B.rawEnd a)
  flatEnd a:=actualOldOrdinaryPathEndpointAdd432 _ _ x y (A.flatEnd a) (B.flatEnd a)
  flatScalar a:=actualOldOrdinaryOriginalFlatPathAdd432 _ _ (A.flatScalar a) (B.flatScalar a)

def scale(A:ActualOldOrdinaryOriginalRatePair432 x y Read)(c d:ℂ):ActualOldOrdinaryOriginalRatePair432 x y Read where
  raw a:=(A.raw a).scale c
  flat a:=(A.flat a).scale d
  shape a:=(A.shape a).scale c d
  rawReserve a ha:=(A.rawReserve a ha).scale c
  flatReserve a ha:=(A.flatReserve a ha).scale d
  rawEnd a:=actualOldOrdinaryPathEndpointScale432 _ x y (A.rawEnd a) c
  flatEnd a:=actualOldOrdinaryPathEndpointScale432 _ x y (A.flatEnd a) d
  flatScalar a:=actualOldOrdinaryOriginalFlatPathScale432 d _ (A.flatScalar a)

def mul(A:ActualOldOrdinaryOriginalRatePair432 x y Read)(B:ActualOldOrdinaryOriginalRatePair432 y z Read):ActualOldOrdinaryOriginalRatePair432 x z Read where
  raw a:=(A.raw a).mul (B.raw a)
  flat a:=(A.flat a).mul (B.flat a)
  shape a:=(A.shape a).mul (B.shape a)
  rawReserve a ha:=(A.rawReserve a ha).mul ha (B.rawReserve a ha)
  flatReserve a ha:=(A.flatReserve a ha).mul ha (B.flatReserve a ha)
  rawEnd a:=actualOldOrdinaryPathEndpointMul432 _ _ x y z (A.rawEnd a) (B.rawEnd a)
  flatEnd a:=actualOldOrdinaryPathEndpointMul432 _ _ x y z (A.flatEnd a) (B.flatEnd a)
  flatScalar a:=actualOldOrdinaryOriginalFlatPathMul432 _ _ (A.flatScalar a) (B.flatScalar a)

def adj(A:ActualOldOrdinaryOriginalRatePair432 x y Read):ActualOldOrdinaryOriginalRatePair432 y x Read where
  raw a:=(A.raw a).adj
  flat a:=(A.flat a).adj
  shape a:=(A.shape a).adj
  rawReserve a ha:=(A.rawReserve a ha).adj
  flatReserve a ha:=(A.flatReserve a ha).adj
  rawEnd a:=actualOldOrdinaryPathEndpointAdj432 _ x y (A.rawEnd a)
  flatEnd a:=actualOldOrdinaryPathEndpointAdj432 _ x y (A.flatEnd a)
  flatScalar a:=actualOldOrdinaryOriginalFlatPathAdj432 _ (A.flatScalar a)

def reserveFlat4(A:ActualOldOrdinaryOriginalRatePair432 x y Read)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 (2*a) (A.flat a) (A.flat (2*(2*a))):=
  ((A.flatReserve a ha).trans (A.flatReserve (2*a) (by positivity))).weaken (by linarith)
end ActualOldOrdinaryOriginalRatePair432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.one
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.add
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.scale
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.adj
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.reserveFlat4
