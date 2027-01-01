import ActualOldNativeCoarseBoxOrderedFacePositive432
import OriginalActualPhysicalRowInputCore851
import ActualOldNativeCoarseBoxSortedFaceIndex432
import ActualOldNativeAxialAverageChord432
/-! Actual ordered internal face budget of the one larger
rectangle equals at most twice the true registered positive
physical fine face sum of the same fixed-radius Box. True
physical lower face key, no raw winding shortening or extra
signed-channel multiplication. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldRectOrderedFaceBoxBound432
    (X:XuGap.ActualPhysicalRowPriceBinding851.Input (n:=N.val) (m:=M.val) (F:=(RegisteredFace N.val)) (B:=RegisteredBond M.val) (C:=(RegisteredFace M.val)) (K:=RegisteredComplement M.val))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (L p K:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hp:p≤K*L)(hpn:p≤N.val)(f:(RegisteredFace M.val)):
    actualOldRectOrderedFaceSum432 X.U (fineCenter L hL hNM f.1) p≤
      2*∑q∈actualOldNativeRegisteredFineBox432 (N:=N) L (K+2) f,chord (X.fineGroup q):=by
  classical
  let root:=fineCenter L hL hNM f.1
  let e:=actualOldRectInternalFaceRead432 root p
  have hsub:(Finset.univ.image e)⊆actualOldNativeRegisteredFineBox432 (N:=N) L (K+2) f:=by
    intro q hq
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldCoarseBoxParentRadius432 L p K hL hNM hp f.1 a.val.1⟩
  have hread:∀a:ActualOldRectInternalSortedFace432 p,
    chord (plaquetteGroup X.U (actualOldFramePatchSite432 root p a.val.1) a.val.2.1 a.val.2.2)=
      chord (X.fineGroup (e a)):=by
    intro a
    unfold Input.fineGroup
    rw [(hFine (e a)).1,(hFine (e a)).2.1,(hFine (e a)).2.2]
    have ha:=actualOldSortedFacePlaneAxis432 a.val.2.1 a.val.2.2 a.property.1
    change chord (plaquetteGroup X.U (actualOldFramePatchSite432 root p a.val.1) a.val.2.1 a.val.2.2)=
      chord (plaquetteGroup X.U (actualOldFramePatchSite432 root p a.val.1)
      (orderedFaceAxis (actualOldSortedFacePlane432 a.val.2.1 a.val.2.2 a.property.1) 0)
      (orderedFaceAxis (actualOldSortedFacePlane432 a.val.2.1 a.val.2.2 a.property.1) 1))
    rw [ha.1,ha.2]
  rw [actualOldRectOrderedFaceSumPositive432]
  have heq:(∑a:ActualOldRectInternalSortedFace432 p,chord (plaquetteGroup X.U
      (actualOldFramePatchSite432 root p a.val.1) a.val.2.1 a.val.2.2))=∑a,chord (X.fineGroup (e a)):=Finset.sum_congr rfl (fun a _=>hread a)
  rw [heq]
  have hsum:(∑f∈Finset.univ.image e,chord (X.fineGroup f))=∑a:ActualOldRectInternalSortedFace432 p,chord (X.fineGroup (e a)):=by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h=>actualOldRectInternalFaceReadInjective432 root p hpn h
  rw [←hsum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Real.sqrt_nonneg _)) (by norm_num)

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldRectOrderedFaceBoxBound432
