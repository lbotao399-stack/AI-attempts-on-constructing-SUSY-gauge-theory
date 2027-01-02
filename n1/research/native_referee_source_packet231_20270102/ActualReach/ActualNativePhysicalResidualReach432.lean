import ActualNativePhysicalFinePathReach432
import ActualOldNativeCompressionProductEndpoint432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(rm:Link n→List Read)(a:ℝ)(ha:0<a)
local notation "X" => actualOldNativeCompressionFineSite432 L hL hn
variable (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1)
variable {A B:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
variable (u:ActualNativePhysicalPathReach432 A (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)) (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)) s a)(v:ActualNativePhysicalPathReach432 B (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)) (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)) s a)
variable (h:ActualOldNativeFixedCountableShape432 A B)
local notation "Res" => actualOldNativeCompressionGroupedResidual432 ⟨A,B,h.shape,h.sameLift⟩ L hL hn U rm a
theorem actualNativePhysicalResidualActive432(i j:(ActualOldNativeSpinCompression432 n m))(p:A.Path i j)(hp:(Res).coeff i j p≠0):
    A.coeff i j p≠0∨B.coeff i j (h.shape i j p)≠0:=by
  by_contra hh
  push_neg at hh
  apply hp
  change B.coeff i j (h.shape i j p)*_ - A.coeff i j p=0
  rw [hh.1,hh.2,zero_mul,sub_zero]
def actualNativePhysicalResidualReach432
    (hA:ActualOldNativePathEndpointMod432 A (fun i=>toNativeSite (X i)) (fun i=>toNativeSite (X i)))
    (hB:ActualOldNativePathEndpointMod432 B (fun i=>toNativeSite (X i)) (fun i=>toNativeSite (X i))):
    ActualNativePhysicalPathReach432 (Res) (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)) (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)) s a where
  len i j p:=u.len i j p+(canonicalRoute (A.lift i j p)).length
  weight i j p:=by
    change A.weight i j p * Real.exp (a*(canonicalRoute (A.lift i j p)).length)=_
    rw [u.weight,←Real.exp_add]
    congr 1
    push_cast
    ring
  endpoints i j p hp:=by
    have hl:=actualNativePhysicalReachLengthEq432 u v h ha i j p
    rcases actualNativePhysicalResidualActive432 L hL hn U rm a h i j p hp with hp|hp
    · have h0:=u.endpoints i j p hp
      omega
    · have h0:=v.endpoints i j (h.shape i j p) hp
      omega
  left i j p hp r hr:=by
    have hl:=actualNativePhysicalReachLengthEq432 u v h ha i j p
    rcases List.mem_append.mp hr with hr|hr
    · rcases actualNativePhysicalResidualActive432 L hL hn U rm a h i j p hp with hp|hp
      · have h0:=u.left i j p hp r hr
        omega
      · have hr':r∈B.reads i j (h.shape i j p):=by rw [←h.sameReads];exact hr
        have h0:=v.left i j (h.shape i j p) hp r hr'
        omega
    · obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr
      rw [hs e r her]
      have h0:=actualNativePhysicalParentPathReadBound432 L hL hn (X i) (canonicalRoute (A.lift i j p)) e he
      omega
  right i j p hp r hr:=by
    have hl:=actualNativePhysicalReachLengthEq432 u v h ha i j p
    rcases List.mem_append.mp hr with hr|hr
    · rcases actualNativePhysicalResidualActive432 L hL hn U rm a h i j p hp with hp|hp
      · have h0:=u.right i j p hp r hr
        omega
      · have hr':r∈B.reads i j (h.shape i j p):=by rw [←h.sameReads];exact hr
        have h0:=v.right i j (h.shape i j p) hp r hr'
        omega
    · obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr
      rw [hs e r her]
      have hEnd:endSigned (X i) (canonicalRoute (A.lift i j p))=X j:=by
        rcases actualNativePhysicalResidualActive432 L hL hn U rm a h i j p hp with hp|hp
        · exact actualOldNativePathEndpointCanonical432 hA i j p hp
        · rw [h.sameLift]
          exact actualOldNativePathEndpointCanonical432 hB i j (h.shape i j p) hp
      have h0:=actualNativePhysicalParentPathRightBound432 L hL hn (X i) (canonicalRoute (A.lift i j p)) e he
      rw [hEnd] at h0
      omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalResidualReach432
