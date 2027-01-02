import ActualIntrinsicLocalSeedCompletionJan02
import OriginalActualOrdinaryProjectedComponentWindow851

/-! Positive query answers are determined by the actual local
mandatory raw owner labels. Do not enumerate independent
seed bit choices after the original component descriptor. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualChosenSeedSector851
open XuGap.ActualOrdinaryProjectedComponentWindow851
open XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {F B Site:Type}[DecidableEq F][DecidableEq B][DecidableEq Site]
local notation "RawSeed"=>F⊕(B⊕Site)

def actualSeedFinePartJan02(Q:Finset RawSeed):Finset F:=
  Q.toList.filterMap (fun s=>match s with | .inl f=>some f | _=>none) |>.toFinset
def actualSeedNoisePartJan02(Q:Finset RawSeed):Finset B:=
  Q.toList.filterMap (fun s=>match s with | .inr (.inl b)=>some b | _=>none) |>.toFinset
def actualSeedBadPartJan02(Q:Finset RawSeed):Finset Site:=
  Q.toList.filterMap (fun s=>match s with | .inr (.inr b)=>some b | _=>none) |>.toFinset

theorem actualSeedFinePartMemJan02(Q:Finset RawSeed)(f:F):
    f∈actualSeedFinePartJan02 Q↔(.inl f:RawSeed)∈Q:=by
  simp [actualSeedFinePartJan02,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,h⟩
    rcases s with s|s|s <;> simp_all
  · intro h;exact ⟨.inl f,h,rfl⟩
theorem actualSeedNoisePartMemJan02(Q:Finset RawSeed)(f:B):
    f∈actualSeedNoisePartJan02 Q↔(.inr (.inl f):RawSeed)∈Q:=by
  simp [actualSeedNoisePartJan02,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,h⟩
    rcases s with s|s|s <;> simp_all
  · intro h;exact ⟨.inr (.inl f),h,rfl⟩
theorem actualSeedBadPartMemJan02(Q:Finset RawSeed)(f:Site):
    f∈actualSeedBadPartJan02 Q↔(.inr (.inr f):RawSeed)∈Q:=by
  simp [actualSeedBadPartJan02,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,h⟩
    rcases s with s|s|s <;> simp_all
  · intro h;exact ⟨.inr (.inr f),h,rfl⟩

/-- Query masks and true positive answers are reconstructed
from the immutable actual typed owner sets, not from a
second independently chosen subset of potential seeds. -/
def actualIntrinsicSeedBitsFromOwnersJan02(Q owners:Finset RawSeed):
    ActualIntrinsicSeedBitQueryJan02 (F:=F)(B:=B)(Site:=Site) where
  fineRead:=actualSeedFinePartJan02 Q
  noiseRead:=actualSeedNoisePartJan02 Q
  badRead:=actualSeedBadPartJan02 Q
  fineYes:=actualSeedFinePartJan02 (owners∩Q)
  noiseYes:=actualSeedNoisePartJan02 (owners∩Q)
  badYes:=actualSeedBadPartJan02 (owners∩Q)
  fineSub:=fun f hf=>(actualSeedFinePartMemJan02 Q f).mpr
    (Finset.mem_inter.mp ((actualSeedFinePartMemJan02 (owners∩Q) f).mp hf)).2
  noiseSub:=fun f hf=>(actualSeedNoisePartMemJan02 Q f).mpr
    (Finset.mem_inter.mp ((actualSeedNoisePartMemJan02 (owners∩Q) f).mp hf)).2
  badSub:=fun f hf=>(actualSeedBadPartMemJan02 Q f).mpr
    (Finset.mem_inter.mp ((actualSeedBadPartMemJan02 (owners∩Q) f).mp hf)).2

theorem actualIntrinsicSeedBitsReadEqJan02(Q owners:Finset RawSeed):
    actualIntrinsicSeedReadJan02 (actualIntrinsicSeedBitsFromOwnersJan02 Q owners)=Q:=by
  ext x
  rcases x with x|x|x <;>
    simp [actualIntrinsicSeedReadJan02,actualIntrinsicSeedBitsFromOwnersJan02,
      actualChosenSeeds,actualSeedFinePartMemJan02,actualSeedNoisePartMemJan02,actualSeedBadPartMemJan02]

theorem actualIntrinsicSeedBitsYesEqJan02(Q owners:Finset RawSeed):
    actualIntrinsicSeedYesJan02 (actualIntrinsicSeedBitsFromOwnersJan02 Q owners)=owners∩Q:=by
  ext x
  rcases x with x|x|x <;>
    simp [actualIntrinsicSeedYesJan02,actualIntrinsicSeedBitsFromOwnersJan02,
      actualChosenSeeds,actualSeedFinePartMemJan02,actualSeedNoisePartMemJan02,actualSeedBadPartMemJan02]

section ActualPhysicalJoin
variable {n m:ℕ}[NeZero n][NeZero m]
variable {V Comp S:Type}[DecidableEq S][Fintype S][DecidableEq Comp]
variable (D:V→ActualOrdinaryDecoratedRead n m)(L:ℕ)
variable (p:V→Comp)(c:Comp)
variable (hp:∀v u,p v=p u↔(actualOrdinaryProjectedComponents D L).Reachable v u)
variable (selected Q:Finset S)(owner:(↥selected)→V)
variable (seedSites:S→Finset (NativeSite m))
variable (hOwner:∀s:↥selected,seedSites s.val⊆ordinaryOutputCompleteSupport L (D (owner s)))

/-- Genuine local selected queried positive seed is in the
same actual graph component: every query seed has a true
physical incident site registered to a local vertex; its
actual mandatory owner includes that same site. No inference
from numeric nonzero or from a guessed component anchor. -/
theorem actualSelectedSeedQueryOwnedJan02(s:↥selected)(v:V)(hv:p v=c)
    (x:NativeSite m)(hx:x∈seedSites s.val)
    (hread:x∈ordinaryOutputCompleteSupport L (D v)):
    p (owner s)=c:=by
  exact ((hp (owner s) v).mpr (actualOrdinarySharedOutputRead_join D L
    (owner s) v x (hOwner s hx) hread)).trans hv

/-- Intrinsic mandatory raw owner union, on the selected raw
labels. The actual physical compiler identifies this with
the literal union of the local B owner's raw key records. -/
def actualIntrinsicSelectedOwnerUnionJan02:Finset S:=by
  classical exact (selected.attach.filter (fun s=>p (owner s)=c)).image Subtype.val

theorem actualIntrinsicSelectedOwnerUnionMemJan02(s:↥selected):
    s.val∈actualIntrinsicSelectedOwnerUnionJan02 p c selected owner↔p (owner s)=c:=by
  classical
  unfold actualIntrinsicSelectedOwnerUnionJan02
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨s',⟨_,hs⟩,he⟩
    have h:s'=s:=Subtype.ext he
    simpa [h] using hs
  · intro hs
    exact ⟨s,⟨Finset.mem_attach _ _,hs⟩,rfl⟩

theorem actualQueriedSeedBitsFromOwnersJan02
    (hQuery:∀s:↥selected,s.val∈Q→∃v:V,p v=c∧
      ∃x∈seedSites s.val,x∈ordinaryOutputCompleteSupport L (D v)):
    selected∩Q=(actualIntrinsicSelectedOwnerUnionJan02 p c selected owner)∩Q:=by
  classical
  ext s
  constructor
  · rintro hs
    obtain ⟨hsel,hq⟩:=Finset.mem_inter.mp hs
    obtain ⟨v,hv,x,hx,hread⟩:=hQuery ⟨s,hsel⟩ hq
    have h:=actualSelectedSeedQueryOwnedJan02 D L p c hp selected owner seedSites hOwner
      ⟨s,hsel⟩ v hv x hx hread
    exact Finset.mem_inter.mpr ⟨(actualIntrinsicSelectedOwnerUnionMemJan02 p c selected owner ⟨s,hsel⟩).mpr h,hq⟩
  · rintro hs
    obtain ⟨ho,hq⟩:=Finset.mem_inter.mp hs
    unfold actualIntrinsicSelectedOwnerUnionJan02 at ho
    obtain ⟨s',_,he⟩:=Finset.mem_image.mp ho
    exact Finset.mem_inter.mpr ⟨he ▸ s'.property,hq⟩
end ActualPhysicalJoin
end
end Step17Source.Occupied.Marked
