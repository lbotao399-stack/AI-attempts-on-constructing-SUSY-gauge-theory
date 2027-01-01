import ActualOrdinaryA0NativeCenteredRootCanonicalRoute432

/-! Native original signed path geometry and complete positive-stored
read list, using the literal original finite SU2 Site/Link/Config
types. No reconstructed Paper macro equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

variable {n:ℕ} [NeZero n]

def actualA0OriginalNativeSiteCoord432(x:Site n):Fin 4→ZMod n:=
  fun k=>ZMod.finEquiv n (coord x k)

def actualA0OriginalNativeSiteOfCoord432(x:Fin 4→ZMod n):Site n:=
  ((ZMod.finEquiv n).symm (x 0),(ZMod.finEquiv n).symm (x 1),
    (ZMod.finEquiv n).symm (x 2),(ZMod.finEquiv n).symm (x 3))

theorem actualA0OriginalNativeCoordSite432(x:Fin 4→ZMod n):
    actualA0OriginalNativeSiteCoord432 (actualA0OriginalNativeSiteOfCoord432 x)=x:=by
  funext k
  fin_cases k <;> simp [actualA0OriginalNativeSiteCoord432,actualA0OriginalNativeSiteOfCoord432,coord]

theorem actualA0OriginalNativeSiteCoordInv432(x:Site n):
    actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeSiteCoord432 x)=x:=by
  rcases x with ⟨x0,x1,x2,x3⟩
  simp [actualA0OriginalNativeSiteCoord432,actualA0OriginalNativeSiteOfCoord432,coord]

theorem actualA0OriginalNativeStepCoord432(x:Site n)(s:Step)(k:Fin 4):
    actualA0OriginalNativeSiteCoord432 (stepEnd x s) k=
      actualA0OriginalNativeSiteCoord432 x k+(signedNet [s] k:ZMod n):=by
  rcases s with j|j <;> fin_cases j <;> fin_cases k <;>
    simp [actualA0OriginalNativeSiteCoord432,stepEnd,advance,retreat,coord,signedNet,List.count_cons,beq_iff_eq,map_add,map_sub,sub_eq_add_neg]

theorem actualA0OriginalNativeSignedEndCoord432(x:Site n)(p:List Step)(k:Fin 4):
    actualA0OriginalNativeSiteCoord432 (endSigned x p) k=
      actualA0OriginalNativeSiteCoord432 x k+(signedNet p k:ZMod n):=by
  induction p generalizing x with
  | nil=>simp [endSigned,signedNet]
  | cons s p ih=>
    change actualA0OriginalNativeSiteCoord432 (endSigned (stepEnd x s) p) k=_
    rw [ih,actualA0OriginalNativeStepCoord432]
    have he:signedNet (s::p) k=signedNet [s] k+signedNet p k:=
      signedNet_append [s] p k
    rw [he,Int.cast_add,add_assoc]

/-- True signed path reads the stored positive predecessor when reversed. -/
def actualA0OriginalNativeStepRead432(x:Site n):Step→Link n
  | .inl j=>(x,j)
  | .inr j=>(retreat x j,j)

def actualA0OriginalNativeRouteReads432(x:Site n):List Step→List (Link n)
  | []=>[]
  | s::p=>actualA0OriginalNativeStepRead432 x s::
    actualA0OriginalNativeRouteReads432 (stepEnd x s) p

theorem actualA0OriginalNativeRouteReadLength432(x:Site n)(p:List Step):
    (actualA0OriginalNativeRouteReads432 x p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualA0OriginalNativeRouteReads432,ih]

theorem actualA0OriginalNativeRouteReadTransport432(U V:Config n)(x:Site n)(p:List Step)
    (h:∀e∈actualA0OriginalNativeRouteReads432 x p,U e=V e):
    signedTransport U x p=signedTransport V x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hfirst:stepUnit U x s=stepUnit V x s:=by
      have he:=h (actualA0OriginalNativeStepRead432 x s) (by simp [actualA0OriginalNativeRouteReads432])
      rcases s with j|j <;> simp_all [stepUnit,actualA0OriginalNativeStepRead432]
    have htail:∀e∈actualA0OriginalNativeRouteReads432 (stepEnd x s) p,U e=V e:=
      fun e he=>h e (by simp [actualA0OriginalNativeRouteReads432,he])
    simp only [signedTransport,hfirst,ih _ htail]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

def actualA0OriginalNativeCenteredRootRoute432(x:Site N.val)(z:LiftVector):List Step:=
  canonicalRoute (actualA0NativeCenteredRootLift432 step (actualA0OriginalNativeSiteCoord432 x) z)

def actualA0OriginalNativeCenteredRootReads432(x:Site N.val)(z:LiftVector):List (Link N.val):=
  actualA0OriginalNativeRouteReads432 x (actualA0OriginalNativeCenteredRootRoute432 step x z)

include hNM

theorem actualA0OriginalNativeCenteredRootRouteEnd432(x:Site N.val)(z:LiftVector):
    endSigned x (actualA0OriginalNativeCenteredRootRoute432 step x z)=
      actualA0OriginalNativeSiteOfCoord432
        (actualA0NativeCenteredRootSite432 (N:=N) step
          (actualA0NativeStationaryCoarseShift432 (M:=M) step (actualA0OriginalNativeSiteCoord432 x) z)):=by
  rw [←actualA0OriginalNativeSiteCoordInv432 (endSigned x _)]
  congr 1
  funext k
  rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeCenteredRootRoute432,canonicalRoute_net]
  exact actualA0NativeCenteredRootLiftEnd432 step hNM (actualA0OriginalNativeSiteCoord432 x) z k

omit hNM

theorem actualA0OriginalNativeCenteredRootReadLength432(x:Site N.val)(z:LiftVector):
    (actualA0OriginalNativeCenteredRootReads432 step x z).length≤
      step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=by
  rw [actualA0OriginalNativeCenteredRootReads432,actualA0OriginalNativeRouteReadLength432]
  exact actualA0NativeCenteredRootRouteLength432 step (actualA0OriginalNativeSiteCoord432 x) z

theorem actualA0OriginalNativeCenteredRootTransportRead432(U V:Config N.val)
    (x:Site N.val)(z:LiftVector)
    (h:∀e∈actualA0OriginalNativeCenteredRootReads432 step x z,U e=V e):
    signedTransport U x (actualA0OriginalNativeCenteredRootRoute432 step x z)=
      signedTransport V x (actualA0OriginalNativeCenteredRootRoute432 step x z):=
    actualA0OriginalNativeRouteReadTransport432 U V x _ h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeSignedEndCoord432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRouteReadLength432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRouteReadTransport432

#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootReadLength432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootTransportRead432
