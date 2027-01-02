import ActualOldOrdinaryOriginalCoarseLiftRepair432
import ActualOldOrdinaryOriginalTuplePath432
import ActualOldOrdinaryOriginalFreeEndEndpoint432
/-! Exact chart shift between old centered root Ly and old smooth
compression coordinate Ly+(L−1)/2. Shift both actual field reads and
stored AP cuts, preserving signed predecessor and route endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
set_option maxHeartbeats 1400000
variable {N M:ℕ}[NeZero N][NeZero M]

def actualOldOrdinaryOriginalShiftField432(N:ℕ)(b:Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2):
    ((Fin 4→ZMod N)×Fin 4)→SU2:=fun e=>U (e.1-b,e.2)

theorem actualOldOrdinaryOriginalShiftStepEnd432(N:ℕ)(x b:Fin 4→ZMod N)(s:Step):
    actualOldOrdinaryOriginalStepEnd432 N (x+b) s=actualOldOrdinaryOriginalStepEnd432 N x s+b:=by
  cases s <;> simp only [actualOldOrdinaryOriginalStepEnd432] <;> abel

theorem actualOldOrdinaryOriginalShiftPathTransport432(N:ℕ)(x b:Fin 4→ZMod N)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(p:List Step):
    actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalShiftField432 N b U) (x+b) p=
      actualOldOrdinaryOriginalPathTransport432 N U x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOldOrdinaryOriginalPathTransport432]
    rw [actualOldOrdinaryOriginalShiftStepEnd432,ih]
    cases s with
    | inl i=>simp [actualOldOrdinaryOriginalShiftField432]
    | inr i=>
      have h:x+b-Pi.single i 1-b=x-Pi.single i 1:=by abel
      simp [actualOldOrdinaryOriginalShiftField432,h]

theorem actualOldOrdinaryOriginalShiftStoredAP432(N:ℕ)(cut x b:Fin 4→ZMod N)(s:Step):
    actualOldOrdinaryOriginalStoredAP432 N (cut+b) (x+b) s=actualOldOrdinaryOriginalStoredAP432 N cut x s:=by
  cases s with
  | inl i=>simp [actualOldOrdinaryOriginalStoredAP432,actualOldOrdinaryOriginalStoredRead432]
  | inr i=>
    simp only [actualOldOrdinaryOriginalStoredAP432,actualOldOrdinaryOriginalStoredRead432,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same]
    rw [show x i+b i-1=(x i-1)+b i by abel]
    have h:(x i-1+b i=cut i+b i)↔x i-1=cut i:=⟨add_right_cancel,fun h=>congrArg (fun t=>t+b i) h⟩
    simp only [h]

theorem actualOldOrdinaryOriginalShiftPathAP432(N:ℕ)(cut x b:Fin 4→ZMod N)(p:List Step):
    actualOldOrdinaryOriginalPathAP432 N (cut+b) (x+b) p=actualOldOrdinaryOriginalPathAP432 N cut x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>rw [actualOldOrdinaryOriginalPathAP432,actualOldOrdinaryOriginalPathAP432,
      actualOldOrdinaryOriginalShiftStoredAP432,actualOldOrdinaryOriginalShiftStepEnd432,ih]

theorem actualOldOrdinaryOriginalSmoothRootShift432(L:ℕ)(hL:0<L)(hNM:N=L*M)(y:Site M):
    actualOldOrdinaryOriginalSmoothRoot432 N M L (toNativeSite y)=
      toNativeSite (fineCenter L hL hNM y)+(fun _=>(((L-1)/2:ℕ):ZMod N)):=by
  funext i
  unfold actualOldOrdinaryOriginalSmoothRoot432
  change ((L*((toNativeSite y) i).val+(L-1)/2:ℕ):ZMod N)=
    ((coord (fineCenter L hL hNM y) i).val:ZMod N)+(((L-1)/2:ℕ):ZMod N)
  have hy:((toNativeSite y) i).val=(coord y i).val:=by
    change (((coord y i).val:ℕ):ZMod M).val=_
    rw [ZMod.val_natCast_of_lt (coord y i).isLt]
  rw [hy,fineCenterCoord,Nat.cast_add]

theorem actualOldOrdinaryOriginalShiftedCompatibleCoarseWord432(L:ℕ)(hL:0<L)(hNM:N=L*M)(Ustar:Config M)(V:Config N)(g:Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:Site M,g (fineCenter L hL hNM v)=1)(x:Site M)(p:List Step):
    let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N))
      (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))
    chord (actualOldOrdinaryOriginalPathTransport432 N W (actualOldOrdinaryOriginalSmoothRoot432 N M L (toNativeSite x))
      (actualOldOrdinaryOriginalFineCoarseLift432 L p)*
      (actualOldOrdinaryOriginalPathTransport432 M (actualOldOrdinaryOriginalTupleField432 Ustar) (toNativeSite x) p)⁻¹)≤
      2*(L:ℝ)*d0*(p.length:ℝ):=by
  dsimp only []
  rw [actualOldOrdinaryOriginalSmoothRootShift432 L hL hNM x,actualOldOrdinaryOriginalShiftPathTransport432,
    actualOldOrdinaryOriginalTupleTransport432,actualOldOrdinaryOriginalTupleTransport432]
  exact actualOldOrdinaryOriginalCompatibleCoarseWord432 L hL hNM Ustar V g d0 hd χ hχ hRoots x p
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftPathTransport432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftPathAP432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalSmoothRootShift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftedCompatibleCoarseWord432
