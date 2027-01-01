import ActualOldNativeAllChannelCopiedAffineRows432
import OriginalActualCenteredCellDigitCore851
import ActualOldNativeInverseShellUnified432

/-! The true signed channel row anchor in the original physical coarse
metric. Fine rows use the physical centered parent of their signed
face root; noise rows use their actual signed coarse root before the
negative-edge predecessor. The label retains the true channel, the
physical fine child digit and original row orientation/color slots.
No abstract volume multiplicity is assumed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualCenteredCellLabelCount851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section

variable {n:ℕ}[NeZero n]
theorem actualOldNativeAffineSignedSiteInjective432(h:ActualOldNativeAffineChannel432):
    Function.Injective (actualOldNativeAffineSignedSite432 (n:=n) h):=by
  intro x y he
  apply siteCoordInjective
  intro i
  have hh:=congrArg (fun s:ActualFiniteSU2OverlapU01.Site n=>((coord s (h.1 i)).val:ZMod n)) he
  unfold actualOldNativeAffineSignedSite432 at hh
  rw [fromNativeSiteCoord,fromNativeSiteCoord] at hh
  simp only [Equiv.symm_apply_apply] at hh
  by_cases hi:h.2 i=true
  · simpa [hi,toNativeSite] using hh
  · have hf:h.2 i=false:=Bool.eq_false_iff.mpr hi
    simpa [hf,toNativeSite] using hh

theorem actualOldNativeToNativeSiteInjective432 :
    Function.Injective (toNativeSite (m:=n)):=by
  intro x y he
  exact siteCoordInjective x y (fun j=>congr_fun he j)

variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M

abbrev ActualOldNativeAllChannelAnchorLabel432 (L:ℕ):=
  H×((HistTwo×Fin 2×Fin 3×(Fin 4→Fin L))⊕(Fin 4×Fin 3))

def actualOldNativeAllChannelRowAnchor432(r:Row):NativeSite M.val:=
  match r.2 with
  | .inl (f,_,_)=>nativeCenteredParent L (actualOldNativeAffineSignedSite432 r.1 f.1)
  | .inr (b,_)=>toNativeSite (actualOldNativeAffineSignedSite432 r.1 b.1)

def actualOldNativeAllChannelAnchorLabel432(hL:0<L)(r:Row):ActualOldNativeAllChannelAnchorLabel432 L:=
  (r.1,match r.2 with
    | .inl (f,i,c)=>.inl (f.2,i,c,nativeChildOffset L hL (actualOldNativeAffineSignedSite432 r.1 f.1))
    | .inr (b,c)=>.inr (b.2,c))

theorem actualOldNativeAllChannelAnchorInject432(hL:0<L)(hNM:N.val=L*M.val):
    Function.Injective (fun r:Row=>(actualOldNativeAllChannelRowAnchor432 N M L r,
      actualOldNativeAllChannelAnchorLabel432 N M L hL r)):=by
  intro a b he
  rcases a with ⟨h,a|a⟩ <;> rcases b with ⟨k,b|b⟩
  · rcases a with ⟨⟨x,f⟩,i,c⟩
    rcases b with ⟨⟨y,g⟩,j,d⟩
    have hp:=congrArg Prod.fst he
    have hh:=congrArg Prod.snd he
    simp only [actualOldNativeAllChannelAnchorLabel432,Prod.mk.injEq,Sum.inl.injEq] at hh
    obtain ⟨rfl,rfl,rfl,rfl,hdigit⟩:=hh
    change nativeCenteredParent L (actualOldNativeAffineSignedSite432 h x)=
      nativeCenteredParent L (actualOldNativeAffineSignedSite432 h y) at hp
    have hx:=nativeCenteredDigitInjective L hL hNM (Prod.ext hp hdigit)
    have hxy:=actualOldNativeAffineSignedSiteInjective432 h hx
    subst y
    rfl
  · have hh:=congrArg Prod.snd he
    simp [actualOldNativeAllChannelAnchorLabel432] at hh
  · have hh:=congrArg Prod.snd he
    simp [actualOldNativeAllChannelAnchorLabel432] at hh
  · rcases a with ⟨⟨x,i⟩,c⟩
    rcases b with ⟨⟨y,j⟩,d⟩
    have hp:=congrArg Prod.fst he
    have hh:=congrArg Prod.snd he
    simp only [actualOldNativeAllChannelAnchorLabel432,Prod.mk.injEq,Sum.inr.injEq] at hh
    obtain ⟨rfl,rfl,rfl⟩:=hh
    change toNativeSite (actualOldNativeAffineSignedSite432 h x)=
      toNativeSite (actualOldNativeAffineSignedSite432 h y) at hp
    have hxy:=actualOldNativeAffineSignedSiteInjective432 h (actualOldNativeToNativeSiteInjective432 hp)
    subst y
    rfl

theorem actualOldNativeAllChannelAnchorLabelCard432(L:ℕ):
    Fintype.card (ActualOldNativeAllChannelAnchorLabel432 L)=384*(36*L^4+12):=by
  have h6:Fintype.card HistTwo=6:=by decide
  simp [ActualOldNativeAllChannelAnchorLabel432,ActualOldNativeAffineChannel432,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,Fintype.card_perm,h6]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelAnchorInject432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelAnchorLabelCard432
