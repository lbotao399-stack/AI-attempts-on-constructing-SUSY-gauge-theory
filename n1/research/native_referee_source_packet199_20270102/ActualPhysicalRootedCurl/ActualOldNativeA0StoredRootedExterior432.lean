import ActualOldNativeA0StoredExteriorAction432
import ActualOldNativeA0CurlRootedLeaf432
import ActualOldOrdinaryStationaryRootedGeometry432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance rootedExteriorN:NeZero N.val:=⟨N.ne_zero⟩
local instance rootedExteriorM:NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeA0StoredRoot432(step:ActualOrdinaryHistoryStep)(x:Site N.val):Site M.val:=
  actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeRegisteredParent432 (M:=M) step x)
theorem actualOldNativeA0StoredRootCoord432(step:ActualOrdinaryHistoryStep)(x:Site N.val):
    toNativeSite (actualOldNativeA0StoredRoot432 (M:=M) step x)=actualA0OriginalNativeRegisteredParent432 (M:=M) step x:=by
  unfold actualOldNativeA0StoredRoot432
  rw [rawTopNativeDirectStoredOriginalSite432]
  exact (actualOldNativeSiteEquiv432 M).apply_symm_apply _
theorem actualOldNativeA0EndpointSignedRoute432(step:ActualOrdinaryHistoryStep)(x:Site N.val)(z:LiftVector):
    rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z=
      endSigned (actualOldNativeA0StoredRoot432 (M:=M) step x) (canonicalRoute z):=by
  have h:toNativeSite (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z)=
      toNativeSite (endSigned (actualOldNativeA0StoredRoot432 (M:=M) step x) (canonicalRoute z)):=by
    unfold rawTopNativeA0PhysicalEndpoint432
    rw [rawTopNativeDirectStoredOriginalSite432]
    change (actualOldNativeSiteEquiv432 M) ((actualOldNativeSiteEquiv432 M).symm _) = _
    rw [Equiv.apply_symm_apply]
    funext k
    change actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
      actualOldNativeCoord432 (endSigned (actualOldNativeA0StoredRoot432 (M:=M) step x) (canonicalRoute z)) k
    rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
    change _ = toNativeSite (actualOldNativeA0StoredRoot432 (M:=M) step x) k+(z k:ZMod M.val)
    rw [actualOldNativeA0StoredRootCoord432]
  exact (actualOldNativeSiteEquiv432 M).injective h

def actualOldNativeStoredFace432(j i:Fin 4)(h : j < i):HistFace 2:=
  ⟨{j,i},by simp [ne_of_lt h]⟩
theorem actualOldNativeStoredFaceEntry432(j i k a:Fin 4)(h : j < i):
    actualHistD1Coeff432 (actualOldNativeStoredFace432 j i h) k a=
      (if k=i ∧ a=j then 1 else 0)-(if k=j ∧ a=i then 1 else 0):=by
  revert j i k a h
  decide

theorem actualOldNativeStoredFaceCurlRead432 {n:ℕ}[NeZero n](A:Cochain n)(x:Site n)(j i:Fin 4)(h : j < i):
    (∑k:Fin 4,∑a:Fin 4,(actualHistD1Coeff432 (actualOldNativeStoredFace432 j i h) k a:ℝ)*
      (A (advance x a,k)-A (x,k)))=curl A x j i:=by
  have he(k a:Fin 4):(actualHistD1Coeff432 (actualOldNativeStoredFace432 j i h) k a:ℝ)=
      (if k=i ∧ a=j then 1 else 0)-(if k=j ∧ a=i then 1 else 0):=by
    rw [actualOldNativeStoredFaceEntry432 j i k a h]
    simp only [Int.cast_sub,apply_ite,Int.cast_one,Int.cast_zero]
    split <;> simp only [if_pos,if_neg, *]
  simp_rw [he,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
  unfold curl
  simp [ite_and]
  <;> ring
theorem actualOldNativeA0StoredExteriorIsCurl432(step:ActualOrdinaryHistoryStep)(steps:List ActualOrdinaryHistoryStep)
    (B:RawTopPhysicalPotential432 M.val)(x:Site N.val)(j i:Fin 4)(h : j < i)(c:Fin 3):
    actualOldNativeA0StoredExterior432 step steps B x (actualOldNativeStoredFace432 j i h) c=
      curl (fun e=>rawTopOriginalNativeStationaryA0432 N M steps step B e c) x j i:=
  actualOldNativeStoredFaceCurlRead432 (fun e=>rawTopOriginalNativeStationaryA0432 N M steps step B e c) x j i h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredRootCoord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0EndpointSignedRoute432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredExteriorIsCurl432
