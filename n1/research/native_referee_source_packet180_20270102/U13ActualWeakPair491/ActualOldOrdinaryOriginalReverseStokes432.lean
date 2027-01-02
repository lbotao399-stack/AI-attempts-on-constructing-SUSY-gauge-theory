import ActualOldOrdinaryOriginalStokesPhysicalBall432
import ActualOldNativeRawPairReverse432
/-! Actual adjoint leaf reverses the signed original route.
Its inverse canonical route has the same integer lift, but
not the same coordinate order. The true local Stokes price
accounts for this, without identifying distinct paths. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open Step17Source.Occupied.HardTwo XuGap XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalReverseLift432(p:List Step)(i:Fin 4):
    signedNet (reverseGaugeRoute p) i= -signedNet p i:=by
  induction p with
  | nil=>simp [reverseGaugeRoute,signedNet]
  | cons s p ih=>
    rw [reverseGaugeRoute,signedNet_append,ih]
    rw [show signedNet (s::p) i=signedNet ([s]++p) i from rfl,signedNet_append]
    cases s with
    | inl j=>by_cases h:i=j <;> simp_all [signedNet,reverseStep,List.count_cons,eq_comm] <;> omega
    | inr j=>by_cases h:i=j <;> simp_all [signedNet,reverseStep,List.count_cons,eq_comm] <;> omega

theorem actualOldOrdinaryOriginalReverseLength432(p:List Step):(reverseGaugeRoute p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [reverseGaugeRoute,ih]

theorem actualOldOrdinaryOriginalCanonicalReverseSameLift432(z:LiftVector):
    SameLift (reverseGaugeRoute (canonicalRoute z)) (canonicalRoute (-z)):=by
  intro i
  have h:signedNet (reverseGaugeRoute (canonicalRoute z)) i=signedNet (canonicalRoute (-z)) i:=by
    rw [actualOldOrdinaryOriginalReverseLift432,canonicalRoute_net,canonicalRoute_net]
    rfl
  unfold signedNet at h
  omega

theorem actualOldOrdinaryOriginalCanonicalReverseStokesBall432(U:Config N)
    (x y:XuGap.ActualFiniteSU2OverlapU01.Site N)(z:LiftVector)
    (hy:actualOldOrdinaryOriginalRouteEnd432 N (toNativeSite x) (canonicalRoute z)=toNativeSite y)
    (T:ℝ)(hT:0≤T)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite y) (toNativeSite v)≤3*(canonicalRoute z).length+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)(c e:Fin 3):
    let F:=actualOldOrdinaryOriginalTupleField432 U
    let g:=actualOldOrdinaryOriginalPathTransport432 N F (toNativeSite x) (canonicalRoute z)
    let g' :=actualOldOrdinaryOriginalPathTransport432 N F (toNativeSite y) (canonicalRoute (-z))
    ‖adMatrix g⁻¹ c e-adMatrix g' c e‖≤36*((canonicalRoute z).length:ℝ)^2*T:=by
  have hEnd(x:XuGap.ActualFiniteSU2OverlapU01.Site N)(p:List Step):
      actualOldOrdinaryOriginalRouteEnd432 N (toNativeSite x) p=toNativeSite (endSigned x p):=by
    induction p generalizing x with
    | nil=>rfl
    | cons s p ih=>rw [actualOldOrdinaryOriginalRouteEnd432,actualOldOrdinaryOriginalTupleStep432,ih];rfl
  have hy':endSigned x (canonicalRoute z)=y:=by
    rw [hEnd] at hy
    rw [←actualOldOrdinaryOriginalTupleFromTo432 (endSigned x (canonicalRoute z)),←actualOldOrdinaryOriginalTupleFromTo432 y,hy]
  have hlen:(canonicalRoute (-z)).length=(canonicalRoute z).length:=by
    rw [canonicalRoute_length,canonicalRoute_length]
    simp
  have hD:(reverseGaugeRoute (canonicalRoute z)).length+2*(canonicalRoute (-z)).length=3*(canonicalRoute z).length:=by
    rw [actualOldOrdinaryOriginalReverseLength432,hlen];omega
  have hSt:=actualOldOrdinaryOriginalSameLiftLocalAdjoint432 U y
    (reverseGaugeRoute (canonicalRoute z)) (canonicalRoute (-z)) (actualOldOrdinaryOriginalCanonicalReverseSameLift432 z)
    (2*T) (by positivity) (actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432 U y _ T hT (fun v hv i j=>h v (by rwa [hD] at hv) i j)) c e
  rw [hD] at hSt
  have hr:=actualOldNativeSignedReverseTransport432 U x (canonicalRoute z)
  rw [hy'] at hr
  rw [hr] at hSt
  dsimp only []
  rw [actualOldOrdinaryOriginalTupleTransport432,actualOldOrdinaryOriginalTupleTransport432]
  push_cast at hSt
  exact hSt.trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReverseLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReverseLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalReverseSameLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalReverseStokesBall432
