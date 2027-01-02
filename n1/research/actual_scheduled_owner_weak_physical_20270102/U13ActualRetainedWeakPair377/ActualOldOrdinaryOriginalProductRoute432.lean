import ActualOldOrdinaryOriginalLocalStokes432
import ActualOldOrdinaryOriginalCutAPSeam432
/-! Actual product of two signed old direct transports and AP
is the original concatenated route on true intermediate site.
Canonical route of total integer lift has the same AP and the
local Stokes adjoint difference has a concrete finite sorting
price. No mere equality of periodic endpoints. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
set_option maxHeartbeats 1500000
local instance : BEq Step := instBEqOfDecidableEq
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalCanonicalProductSameLift432(z w:LiftVector):
    SameLift (canonicalRoute z++canonicalRoute w) (canonicalRoute (z+w)):=by
  intro i
  have hn:signedNet (canonicalRoute z++canonicalRoute w) i=signedNet (canonicalRoute (z+w)) i:=by
    rw [signedNet_append,canonicalRoute_net,canonicalRoute_net,canonicalRoute_net]
    rfl
  unfold signedNet at hn
  omega

theorem actualOldOrdinaryOriginalRouteAppend432(x:Fin 4→ZMod N)(p q:List Step):
    actualOldOrdinaryOriginalRouteEnd432 N x (p++q)=
      actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalRouteEnd432 N x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [List.cons_append,actualOldOrdinaryOriginalRouteEnd432,ih]

theorem actualOldOrdinaryOriginalTransportAppend432(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N)(p q:List Step):
    actualOldOrdinaryOriginalPathTransport432 N U x (p++q)=
      actualOldOrdinaryOriginalPathTransport432 N U x p*
      actualOldOrdinaryOriginalPathTransport432 N U (actualOldOrdinaryOriginalRouteEnd432 N x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualOldOrdinaryOriginalPathTransport432,actualOldOrdinaryOriginalRouteEnd432]
  | cons s p ih=>
    simp only [List.cons_append,actualOldOrdinaryOriginalPathTransport432,actualOldOrdinaryOriginalRouteEnd432,ih,mul_assoc]

theorem actualOldOrdinaryOriginalAPAppend432(cut x:Fin 4→ZMod N)(p q:List Step):
    actualOldOrdinaryOriginalPathAP432 N cut x (p++q)=
      actualOldOrdinaryOriginalPathAP432 N cut x p*
      actualOldOrdinaryOriginalPathAP432 N cut (actualOldOrdinaryOriginalRouteEnd432 N x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualOldOrdinaryOriginalPathAP432,actualOldOrdinaryOriginalRouteEnd432]
  | cons s p ih=>
    simp only [List.cons_append,actualOldOrdinaryOriginalPathAP432,actualOldOrdinaryOriginalRouteEnd432,ih,mul_assoc]

theorem actualOldOrdinaryOriginalCanonicalProductAP432(cut x y:Fin 4→ZMod N)(z w:LiftVector)
    (hy:actualOldOrdinaryOriginalRouteEnd432 N x (canonicalRoute z)=y):
    actualOldOrdinaryOriginalPathAP432 N cut x (canonicalRoute z)*
      actualOldOrdinaryOriginalPathAP432 N cut y (canonicalRoute w)=
      actualOldOrdinaryOriginalPathAP432 N cut x (canonicalRoute (z+w)):=by
  rw [←hy,←actualOldOrdinaryOriginalAPAppend432]
  exact actualOldOrdinaryOriginalPathAPSameLift432 cut x _ _
    (actualOldOrdinaryOriginalCanonicalProductSameLift432 z w)

theorem actualOldOrdinaryOriginalCanonicalProductStokes432(U:Config N)
    (x:Site N)(y:Fin 4→ZMod N)(z w:LiftVector)
    (hy:actualOldOrdinaryOriginalRouteEnd432 N (toNativeSite x) (canonicalRoute z)=y)
    (δ:ℝ)(hδ:0≤δ)
    (h:∀(a:List Step),a.length≤(canonicalRoute z++canonicalRoute w).length+2*(canonicalRoute (z+w)).length→
      ∀s t:Step,squarePrice U (endSigned x a) s t≤δ)(c e:Fin 3):
    let F:=actualOldOrdinaryOriginalTupleField432 U
    let g₁:=actualOldOrdinaryOriginalPathTransport432 N F (toNativeSite x) (canonicalRoute z)
    let g₂:=actualOldOrdinaryOriginalPathTransport432 N F y (canonicalRoute w)
    let g:=actualOldOrdinaryOriginalPathTransport432 N F (toNativeSite x) (canonicalRoute (z+w))
    ‖adMatrix (g₁*g₂) c e-adMatrix g c e‖≤
      2*(((canonicalRoute z++canonicalRoute w).length+2*(canonicalRoute (z+w)).length:ℕ):ℝ)^2*δ:=by
  dsimp only []
  rw [←hy,←actualOldOrdinaryOriginalTransportAppend432,
    actualOldOrdinaryOriginalTupleTransport432,actualOldOrdinaryOriginalTupleTransport432]
  exact actualOldOrdinaryOriginalSameLiftLocalAdjoint432 U x _ _
    (actualOldOrdinaryOriginalCanonicalProductSameLift432 z w) δ hδ h c e
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalProductSameLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalRouteAppend432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTransportAppend432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAPAppend432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalProductAP432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalProductStokes432
