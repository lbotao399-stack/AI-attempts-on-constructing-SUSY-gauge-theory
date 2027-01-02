import ActualOldNativeSharedRawFullReadRadius432
import ActualOldNativeAllChannelAnchorShell432
/-! Exact physical stored-link cardinal budget for complete all-branch
raw support, via actual parent / axis / child-digit injection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualCenteredCellLabelCount851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1RawCardN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawCardM : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeRawFullReadBallCard432(hL:0<L)(hNM:N.val=L*M.val)
    (q:NativeSite M.val)(D:ℕ):
    (actualOldFineParentWeakSet432 (N:=N) L q D).card≤(2*D+1)^4*(4*L^4):=by
  classical
  let J:=Fin 4×(Fin 4→Fin L)
  let e:Link N.val↪NativeSite M.val×J:=⟨
    fun f=>(nativeCenteredParent L f.1,f.2,nativeChildOffset L hL f.1),by
      intro f g hh
      rcases f with ⟨x,i⟩
      rcases g with ⟨y,j⟩
      have hp:nativeCenteredParent (m:=M.val) L x=nativeCenteredParent L y:=congrArg Prod.fst hh
      have hij:i=j:=congrArg (fun u:NativeSite M.val×J=>u.2.1) hh
      have hd:nativeChildOffset L hL x=nativeChildOffset L hL y:=congrArg (fun u:NativeSite M.val×J=>u.2.2) hh
      have hx:=nativeCenteredDigitInjective L hL hNM (Prod.ext hp hd)
      exact Prod.ext hx hij⟩
  let w:=actualOldFineParentWeakSet432 (N:=N) L q D
  have hs:w.map e⊆(actualSiteBall D q).product (Finset.univ:Finset J):=by
    intro p hp
    obtain ⟨f,hf,rfl⟩:=Finset.mem_map.mp hp
    have hh:nativeSupDist q (nativeCenteredParent L f.1)≤D:=(Finset.mem_filter.mp hf).2
    exact Finset.mem_product.mpr ⟨distInBall D _ _ hh,Finset.mem_univ _⟩
  have hJ:Fintype.card J=4*L^4:=by simp [J,Fintype.card_prod]
  change w.card≤_
  rw [←Finset.card_map e]
  refine (Finset.card_le_card hs).trans ?_
  calc
    _=(actualSiteBall D q).card*(Finset.univ:Finset J).card:=Finset.card_product _ _
    _=(actualSiteBall D q).card*(4*L^4):=by rw [Finset.card_univ,hJ]
    _≤_:=Nat.mul_le_mul_right _ (ballCard D q)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFullReadBallCard432
