import ActualFirstNativeUncutLtreeSupport432
import ActualFirstNativeSignedCoarseLift432
import ActualFirstNativeSignedCenterRootsUltra432

/-! Exact actual physical anchor and finite channel/axis/color label
for every literal first full E1 row. Pair anchor and actual label
injective, so a true radius of raw row anchors has a finite count
before period. No ambient lattice cardinal. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable (N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

abbrev ActualFirstNativeUncutRowLabel432:Type:=(HistTwo×Fin 3)⊕(ActualFirstSignedChannel432×Fin 4×Fin 3)

def actualFirstNativeUncutRowAnchor432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N):ActualFirstNativeUncutRow432 N M→Site (N*2).val
  | .inl p=>p.1.1
  | .inr p=>actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 p.1 (fineCenter L hL hNM p.2.1.1))

def actualFirstNativeUncutRowLabel432 :ActualFirstNativeUncutRow432 N M→ActualFirstNativeUncutRowLabel432
  | .inl p=>.inl (p.1.2,p.2)
  | .inr p=>.inr (p.1,p.2.1.2,p.2.2)

theorem actualFirstNativeCoarseHardRootInjective432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N):
    Function.Injective (fun x:Site M.val=>actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM x)):=by
  intro x y hxy
  have h:=congrArg (fun z=>compoundNativeParent N M L cutN (siteEquiv (N*2) cutF z)) hxy
  unfold actualFirstNativeHardRoot432 at h
  simp only [Equiv.apply_symm_apply] at h
  rw [actualFirstCompoundParentNativeRoot432 N M L hL hNM,actualFirstCompoundParentNativeRoot432 N M L hL hNM] at h
  apply siteCoordInjective
  intro j
  exact congrFun h j

theorem actualFirstNativeUncutRowAnchorLabelInjective432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N):
    Function.Injective (fun r:ActualFirstNativeUncutRow432 N M=>
      (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r,actualFirstNativeUncutRowLabel432 N M r)):=by
  intro r s hEq
  have hA:=congrArg Prod.fst hEq
  have hL' := congrArg Prod.snd hEq
  rcases r with r|r <;> rcases s with s|s
  · rcases r with ⟨⟨x,f⟩,c⟩;rcases s with ⟨⟨y,g⟩,d⟩
    change x=y at hA
    change Sum.inl (f,c)=Sum.inl (g,d) at hL'
    have hp:=Sum.inl.inj hL'
    have hf:f=g:=congrArg Prod.fst hp
    have hc:c=d:=congrArg Prod.snd hp
    subst y;subst g;subst d;rfl
  · cases hL'
  · cases hL'
  · rcases r with ⟨h,⟨x,i⟩,c⟩;rcases s with ⟨g,⟨y,j⟩,d⟩
    change Sum.inr (h,i,c)=Sum.inr (g,j,d) at hL'
    have hp:=Sum.inr.inj hL'
    have hg:h=g:=congrArg Prod.fst hp
    have hij:i=j:=congrArg (fun q:ActualFirstSignedChannel432×Fin 4×Fin 3=>q.2.1) hp
    have hc:c=d:=congrArg (fun q:ActualFirstSignedChannel432×Fin 4×Fin 3=>q.2.2) hp
    subst g;subst j;subst d
    change actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM x))=
      actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM y)) at hA
    rw [actualFirstNativeSignedFineCenter432 N M L hL hNM,actualFirstNativeSignedFineCenter432 N M L hL hNM] at hA
    have hxy:=actualFirstNativeSignedSiteInjective432 h (actualFirstNativeCoarseHardRootInjective432 N M L hL hNM cutF cutN hA)
    rw [hxy]

theorem actualFirstNativeUncutRowAnchorCount432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (root:Site (N*2).val)(R:ℕ):
    (Finset.univ.filter (fun r:ActualFirstNativeUncutRow432 N M=>actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r∈actualFirstNativePathBall432 root R)).card≤
      (2*R+1)^4*Fintype.card ActualFirstNativeUncutRowLabel432:=by
  classical
  let S:=Finset.univ.filter (fun r:ActualFirstNativeUncutRow432 N M=>actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r∈actualFirstNativePathBall432 root R)
  let f:=fun r:ActualFirstNativeUncutRow432 N M=>(actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r,actualFirstNativeUncutRowLabel432 N M r)
  have h:=Finset.card_image_of_injective S (actualFirstNativeUncutRowAnchorLabelInjective432 N M L hL hNM cutF cutN)
  change S.card≤_
  rw [←h]
  calc
    _≤((actualFirstNativePathBall432 root R) ×ˢ (Finset.univ:Finset ActualFirstNativeUncutRowLabel432)).card:=by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
      have hr':actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r∈actualFirstNativePathBall432 root R:=(Finset.mem_filter.mp hr).2
      change (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r,actualFirstNativeUncutRowLabel432 N M r) ∈ ((actualFirstNativePathBall432 root R) ×ˢ (Finset.univ:Finset ActualFirstNativeUncutRowLabel432))
      rw [Finset.mem_product]
      exact ⟨hr',Finset.mem_univ _⟩
    _≤_:=by rw [Finset.card_product,Finset.card_univ]; exact Nat.mul_le_mul_right _ (actualFirstNativePathBallCard432 root R)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutRowAnchorCount432
