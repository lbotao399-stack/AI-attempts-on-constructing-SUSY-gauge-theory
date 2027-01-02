import ActualNativePhysicalPathReach432
import ActualOldNativePhysicalPrimitiveEndpoints432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
variable {m:ℕ}[NeZero m]{Read:Type}
local notation "aSite" => (fun i:ActualOldNativeSpinSite432 m=>toNativeSite i.1)
def actualNativePhysicalBandTransportReach432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeBandTransport432 F U cut rm stride a) aSite aSite s a where
  len _ _ p:=stride*(actualOldNativeBandRoute432 p).length
  weight _ _ p:=by
    change Real.exp (a*(stride:ℝ)*(actualOldNativeBandRoute432 p).length)=_
    push_cast;ring_nf
  endpoints i j p hn:=by
    have he:endSigned i.1 (actualOldNativeBandRoute432 p)=j.1:=by
      by_contra he;exact hn (by simp [actualOldNativeBandTransport432,he])
    rw [←he]
    exact (actualOldNativeWeakEndpointRadius432 i.1 (actualOldNativeBandRoute432 p)).trans (by
      have h : (actualOldNativeBandRoute432 p).length≤stride*((actualOldNativeBandRoute432 p).length) := by simpa using Nat.mul_le_mul_right ((actualOldNativeBandRoute432 p).length) (show 1≤stride by omega)
      omega)
  left i j p hn r hr:=by
    obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    exact (actualOldNativeWeakReadRadius432 i.1 (actualOldNativeBandRoute432 p) e he).trans (by
      have h : (actualOldNativeBandRoute432 p).length≤stride*((actualOldNativeBandRoute432 p).length) := by simpa using Nat.mul_le_mul_right ((actualOldNativeBandRoute432 p).length) (show 1≤stride by omega)
      omega)
  right i j p hn r hr:=by
    have he:endSigned i.1 (actualOldNativeBandRoute432 p)=j.1:=by
      by_contra he;exact hn (by simp [actualOldNativeBandTransport432,he])
    obtain ⟨e,he',her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    apply (actualOldNativeWeakSupTriangle432 (toNativeSite j.1) (toNativeSite i.1) _).trans
    rw [actualOldNativeWeakSupSymm432 (toNativeSite j.1) (toNativeSite i.1),←he]
    have h1:=actualOldNativeWeakEndpointRadius432 i.1 (actualOldNativeBandRoute432 p)
    have h2:=actualOldNativeWeakReadRadius432 i.1 (actualOldNativeBandRoute432 p) e he'
    have h : (actualOldNativeBandRoute432 p).length≤stride*((actualOldNativeBandRoute432 p).length) := by simpa using Nat.mul_le_mul_right ((actualOldNativeBandRoute432 p).length) (show 1≤stride by omega)
    omega

def actualNativePhysicalBandErrorReach432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeBandError432 F U cut η K rm stride a) aSite aSite s a where
  len _ _ p:=stride*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length)
  weight _ _ p:=by
    change Real.exp (a*(stride:ℝ)*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length))=_
    push_cast;ring_nf
  endpoints i j p hn:=by
    have he:endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1:=by
      by_contra he;exact hn (by simp [actualOldNativeBandError432,he])
    rw [←he]
    have h : (actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length≤stride*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length) := by simpa using Nat.mul_le_mul_right ((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length) (show 1≤stride by omega)
    exact (actualOldNativeWeakEndpointRadius432 i.1 (actualOldNativeBandJoinedRoute432 p.1)).trans (by omega)
  left i j p hn r hr:=by
    obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    have h : (actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length≤stride*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length) := by simpa using Nat.mul_le_mul_right ((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length) (show 1≤stride by omega)
    rcases List.mem_append.mp he with he|he
    · exact (actualOldNativeWeakReadRadius432 i.1 (actualOldNativeBandJoinedRoute432 p.1) e he).trans (by omega)
    · exact (actualOldNativeWeakReadRadius432 i.1 (actualOldNativeBandComparisonRoute432 p.1) e he).trans (by omega)
  right i j p hn r hr:=by
    have he:endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1:=by
      by_contra he;exact hn (by simp [actualOldNativeBandError432,he])
    obtain ⟨e,he',her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    apply (actualOldNativeWeakSupTriangle432 (toNativeSite j.1) (toNativeSite i.1) _).trans
    rw [actualOldNativeWeakSupSymm432 (toNativeSite j.1) (toNativeSite i.1),←he]
    have h1:=actualOldNativeWeakEndpointRadius432 i.1 (actualOldNativeBandJoinedRoute432 p.1)
    have h : (actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length≤stride*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length) := by simpa using Nat.mul_le_mul_right ((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length) (show 1≤stride by omega)
    rcases List.mem_append.mp he' with hq|hq
    · have h2:=actualOldNativeWeakReadRadius432 i.1 (actualOldNativeBandJoinedRoute432 p.1) e hq
      omega
    · have h2:=actualOldNativeWeakReadRadius432 i.1 (actualOldNativeBandComparisonRoute432 p.1) e hq
      omega

def actualNativePhysicalBandProjectionReach432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeBandProjection432 F U cut η K rm stride a) aSite aSite s a :=
  let A:=actualNativePhysicalBandTransportReach432 F U cut rm stride hstride a s hs
  let E:=actualNativePhysicalBandErrorReach432 F U cut η K rm stride hstride a s hs
  ((ActualNativePhysicalPathReach432.one aSite s a).add
    (A.mul (ActualNativePhysicalPathReach432.series actualOldNativeBandBinomialCoefficient432 E.pow))).scale (1/2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandProjectionReach432
