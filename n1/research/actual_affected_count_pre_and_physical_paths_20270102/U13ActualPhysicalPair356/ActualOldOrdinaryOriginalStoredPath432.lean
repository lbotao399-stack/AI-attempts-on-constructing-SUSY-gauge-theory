import OriginalActualNativeCanonicalLiftPath851
import ActualOldNativeLocalAdjointNorm432
/-! Literal signed stored path definitions from historical
ActualOccupiedRegularBandSymbolAndPath432 (packet224)
blob482708830363ae80d616288b7f448fd9476ef1dc. Native sites
ZMod and native actual SU2; AP uses true positive stored read,
negative step predecessor and inverse. Path endpoint equals
actual signed net. Adjoint bound uses genuine native adjoint.
This does not assert identical matrix entries in a different
author color basis. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000
local instance : BEq Step := instBEqOfDecidableEq

def actualOldOrdinaryOriginalStepEnd432(N:ℕ)(x:Fin 4→ZMod N)(s:Step):Fin 4→ZMod N:=
  match s with
  | .inl i=>x+Pi.single i 1
  | .inr i=>x-Pi.single i 1

def actualOldOrdinaryOriginalRouteEnd432(N:ℕ)(x:Fin 4→ZMod N):List Step→Fin 4→ZMod N
  | []=>x
  | s::q=>actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalStepEnd432 N x s) q

def actualOldOrdinaryOriginalStoredRead432(N:ℕ)(x:Fin 4→ZMod N)(s:Step):
    (Fin 4→ZMod N)×Fin 4:=
  match s with
  | .inl i=>(x,i)
  | .inr i=>(x-Pi.single i 1,i)

def actualOldOrdinaryOriginalReadList432(N:ℕ)(x:Fin 4→ZMod N):
    List Step→List ((Fin 4→ZMod N)×Fin 4)
  | []=>[]
  | s::q=>actualOldOrdinaryOriginalStoredRead432 N x s::
      actualOldOrdinaryOriginalReadList432 N (actualOldOrdinaryOriginalStepEnd432 N x s) q

def actualOldOrdinaryOriginalStoredAP432(N:ℕ)(cut x:Fin 4→ZMod N)(s:Step):ℂ:=
  let e:=actualOldOrdinaryOriginalStoredRead432 N x s
  if e.1 e.2=cut e.2 then -1 else 1

def actualOldOrdinaryOriginalPathAP432(N:ℕ)(cut x:Fin 4→ZMod N):List Step→ℂ
  | []=>1
  | s::q=>actualOldOrdinaryOriginalStoredAP432 N cut x s*
      actualOldOrdinaryOriginalPathAP432 N cut (actualOldOrdinaryOriginalStepEnd432 N x s) q

def actualOldOrdinaryOriginalPathTransport432(N:ℕ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(x:Fin 4→ZMod N):List Step→SU2
  | []=>1
  | s::q=>
    (match s with
     | .inl i=>U (x,i)
     | .inr i=>(U (x-Pi.single i 1,i))⁻¹)*
      actualOldOrdinaryOriginalPathTransport432 N U (actualOldOrdinaryOriginalStepEnd432 N x s) q

theorem actualOldOrdinaryOriginalPathAPNorm432(N:ℕ)(cut x:Fin 4→ZMod N)(p:List Step):
    ‖actualOldOrdinaryOriginalPathAP432 N cut x p‖=1:=by
  induction p generalizing x with
  | nil=>simp [actualOldOrdinaryOriginalPathAP432]
  | cons s q ih=>
    simp only [actualOldOrdinaryOriginalPathAP432,norm_mul,ih,mul_one]
    unfold actualOldOrdinaryOriginalStoredAP432
    dsimp only []
    split <;> simp

theorem actualOldOrdinaryOriginalRouteNet432(N:ℕ)(x:Fin 4→ZMod N)(p:List Step)(i:Fin 4):
    actualOldOrdinaryOriginalRouteEnd432 N x p i=x i+(signedNet p i:ZMod N):=by
  induction p generalizing x with
  | nil=>simp [actualOldOrdinaryOriginalRouteEnd432,signedNet]
  | cons s p ih=>
    rw [actualOldOrdinaryOriginalRouteEnd432,ih]
    have hn:signedNet (s::p) i=signedNet [s] i+signedNet p i:=signedNet_append [s] p i
    rw [hn,Int.cast_add]
    cases s with
    | inl j=>
      by_cases h:j=i
      · simp [actualOldOrdinaryOriginalStepEnd432,signedNet,h] <;> ring
      · simp [actualOldOrdinaryOriginalStepEnd432,signedNet,h,Ne.symm h,Pi.single_apply] <;> ring
    | inr j=>
      by_cases h:j=i
      · simp [actualOldOrdinaryOriginalStepEnd432,signedNet,h] <;> ring
      · simp [actualOldOrdinaryOriginalStepEnd432,signedNet,h,Ne.symm h,Pi.single_apply] <;> ring

theorem actualOldOrdinaryOriginalCanonicalRouteEnd432(N:ℕ)(x:Fin 4→ZMod N)(z:LiftVector)(i:Fin 4):
    actualOldOrdinaryOriginalRouteEnd432 N x (canonicalRoute z) i=x i+(z i:ZMod N):=by
  rw [actualOldOrdinaryOriginalRouteNet432,canonicalRoute_net]

theorem actualOldOrdinaryOriginalAdjointEntry432(g:SU2)(c d:Fin 3):
    ‖adMatrix g c d‖≤1:=by
  have hh:=actualOldAdjColorColumnsOrtho432 g d d
  have hs:(adjColor g c d)^2≤1:=by
    calc
      _≤∑j:Fin 3,adjColor g j d*adjColor g j d:=by
        rw [pow_two]
        exact Finset.single_le_sum (fun j _=>mul_self_nonneg (adjColor g j d)) (Finset.mem_univ c)
      _=1:=by simpa using hh
  change ‖((adjColor g c d:ℝ):ℂ)‖≤1
  rw [Complex.norm_real,Real.norm_eq_abs]
  nlinarith [abs_nonneg (adjColor g c d),sq_abs (adjColor g c d)]

theorem actualOldOrdinaryOriginalTransportEntry432(N:ℕ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(x:Fin 4→ZMod N)(p:List Step)(c d:Fin 3):
    ‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x p) c d‖≤1:=
  actualOldOrdinaryOriginalAdjointEntry432 _ c d
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPathAPNorm432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalRouteNet432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAdjointEntry432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTransportEntry432
