import ActualOldOrdinaryOriginalShiftedConfig432
import ActualOldNativeWeakPhysicalGeometry432
/-! Exact common translated Vcolumn weak ball. The same original
signed integer witness to nativeSupDist remains valid after the
registered centered chart translation. No independently shifted
field or alternative support. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalShiftDistance432(x y b:Fin 4→ZMod N):
    nativeSupDist (x-b) (y-b)=nativeSupDist x y:=by
  classical
  have h(x y b:Fin 4→ZMod N):nativeSupDist (x-b) (y-b)≤nativeSupDist x y:=by
    obtain ⟨r,hr,hd⟩:=nativeSupSpec x y
    apply Nat.find_min' (existsRadius (x-b) (y-b))
    refine ⟨r,?_,hd⟩
    funext i
    have hh:=congrFun hr i
    simp only [torusShift,Pi.sub_apply] at hh ⊢
    calc
      _=x i+(r i:ZMod N)-b i:=by abel
      _=_:=by rw [hh]
  apply le_antisymm (h x y b)
  have hh:=h (x-b) (y-b) (-b)
  simpa using hh

theorem actualOldOrdinaryOriginalShiftedWeakBall432(b:Fin 4→ZMod N)(U:Config N)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N)(R:ℕ)(T:ℝ)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite (fromNativeSite (toNativeSite x-b))) (toNativeSite v)≤R→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T):
    ∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x) (toNativeSite v)≤R→
      ∀i j:Fin 4,chord (plaquetteGroup (actualOldOrdinaryOriginalShiftConfig432 b U) v i j)≤T:=by
  intro v hv i j
  rw [actualOldOrdinaryOriginalShiftPlaquette432]
  apply h _ _ i j
  have hF(w:Fin 4→ZMod N):toNativeSite (fromNativeSite w)=w:=by funext k;exact fromNativeSiteCoord w k
  rw [hF,hF,actualOldOrdinaryOriginalShiftDistance432]
  exact hv
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftDistance432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftedWeakBall432
