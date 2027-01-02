import Step05ActualNativeSignedPolarBasis432
import Step05ActualNativePhysicalJetPinnedRoots432

/-! Exact support of original signed-channel curvature polarization.
A physical pinned label not in the signed stored occurrence roster
annihilates the entire numbered coefficient; the sign is kept at
actual basis read. The pinned root count is inherited from the
true physical stored inverse label and unchanged ordered word. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator Finset
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local instance :DecidableEq S:=Classical.decEq _
local instance :DecidableEq (Site N.val):=Classical.decEq _
local notation "V"=>RawTopPhysicalPotential432 N.val

def rawTopNativeSignedCovPolar432{k:ℕ}(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:Fin k→S):ℝ:=
  rawTopNativePhysicalPolarized432 (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
    (fun t=>rawTopOrdinarySignedPotential432 N cut center h (rawTopNativePhysicalJetBasis432 (q t)))

def rawTopNativeSignedCovSlotSupport432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val)(p:List Step)(i j:Fin 4):Finset S:=
  ((rawTopNativeCovReadLinks432 x p i j).toFinset.product (Finset.univ:Finset (Fin 3))).image
    (rawTopNativeSignedStoredSlot432 N cut center h)

theorem rawTopNativeSignedCovPolarAbsent432{k:ℕ}(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:Fin k→S)
    (s:Fin k)(hs:q s∉rawTopNativeSignedCovSlotSupport432 N cut center h x p i j):
    rawTopNativeSignedCovPolar432 N cut center h x p i j c q=0:=by
  unfold rawTopNativeSignedCovPolar432
  apply rawTopNativePhysicalCovPolarAbsent432 _ s
  intro l hl a
  rw [rawTopNativeSignedBasisSlotRead432 N cut center h (q s) (l,a)]
  have hne:rawTopNativeSignedStoredSlot432 N cut center h (l,a)≠q s:=by
    intro he
    apply hs
    exact Finset.mem_image.mpr ⟨(l,a),by simp [hl],he⟩
  simp [hne]

theorem rawTopNativeSignedCovSlotSupportCard432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val)(p:List Step)(i j:Fin 4):
    (rawTopNativeSignedCovSlotSupport432 N cut center h x p i j).card≤3*(p.length+4):=by
  unfold rawTopNativeSignedCovSlotSupport432
  refine Finset.card_image_le.trans ?_
  change ((rawTopNativeCovReadLinks432 x p i j).toFinset ×ˢ (Finset.univ:Finset (Fin 3))).card≤_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have h:=List.toFinset_card_le (rawTopNativeCovReadLinks432 x p i j)
  rw [rawTopNativeCovReadLinksLength432] at h
  omega

theorem rawTopNativeSignedCovPinnedRootCard432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(p:List Step)(i j:Fin 4)(q:S):
    ((Finset.univ:Finset (Site N.val)).filter (fun x=>q∈rawTopNativeSignedCovSlotSupport432 N cut center h x p i j)).card≤p.length+4:=by
  classical
  let E:=rawTopNativeSignedStoredSlotEquiv432 N cut center h
  let r:=E.symm q
  have he(x:Site N.val):q∈rawTopNativeSignedCovSlotSupport432 N cut center h x p i j↔
      r.1∈rawTopNativeCovReadLinks432 x p i j:=by
    unfold rawTopNativeSignedCovSlotSupport432
    change q∈((rawTopNativeCovReadLinks432 x p i j).toFinset.product (Finset.univ:Finset (Fin 3))).image E↔_
    constructor
    · intro hq
      obtain ⟨s,hs,he⟩:=Finset.mem_image.mp hq
      have hh:s=r:=E.injective (he.trans (E.apply_symm_apply q).symm)
      subst s
      simpa using hs
    · intro hr
      exact Finset.mem_image.mpr ⟨r,by simp [hr],E.apply_symm_apply q⟩
  simp_rw [he]
  exact rawTopNativeCovPinnedRootCount432 p i j r.1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedCovPolarAbsent432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedCovPinnedRootCard432
