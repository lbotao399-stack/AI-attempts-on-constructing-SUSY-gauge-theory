import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeParentPathLipschitzRebound432
import ActualOldNativeAllChannelSupportRadius432

/-! Actual all-color identity local floor fine-row patch: every physical
stored read lies within one explicit coarse-parent weak ball of its actual
center column. Literal positive local face bank is a finite integer lift
image; no reach assumption for arbitrary fake face bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local instance :DecidableEq (ActualOldIdentityInputRow432 N M H):=Classical.decEq _

theorem actualOldNativeRegisteredFaceBankBaseReach432(x:Site N.val)(R:ℕ)(f:RegisteredFace N.val)
    (hf:f∈actualOldNativeLocalRegisteredFaceBank432 x R):
    actualOldNativeReach432 x f.1 (4*(R+2)):=by
  classical
  unfold actualOldNativeLocalRegisteredFaceBank432 at hf
  obtain ⟨p,_,he⟩:=Finset.mem_map.mp hf
  have hp:= (Finset.mem_product.mp p.property).1
  have hbase:p.val.1=f.1:=by
    exact congrArg Prod.fst he
  rw [←hbase]
  unfold actualOldLocalLiftBoxSites432 at hp
  obtain ⟨d,_,hd⟩:=Finset.mem_image.mp hp
  let z:LiftVector:=fun j=>((d j).val:ℤ)-((R+2:ℕ):ℤ)
  refine ⟨canonicalRoute z,?_,hd⟩
  rw [canonicalRoute_length]
  calc
    _≤∑j:Fin 4,(R+2):=Finset.sum_le_sum (fun j _=>by
      have h0:|z j|≤((R+2:ℕ):ℤ):=by
        dsimp [z]
        apply abs_le.mpr
        constructor <;> have hh: (d j).val<2*(R+2)+1:=(d j).isLt <;> omega
      rw [←Int.natCast_natAbs] at h0
      exact_mod_cast h0)
    _=4*(R+2):=by simp

theorem actualOldNativeCenteredRootParentIdentity432(hL:0<L)(hNM:N.val=L*M.val)(x:Site N.val):
    nativeCenteredParent (m:=M.val) L (actualOldNativeCenteredRoot432 L hL hNM x)=nativeCenteredParent L x:=by
  have h:=fineCenterParent L hL hNM (physicalParent (m:=M.val) L x)
  unfold physicalParent at h
  funext j
  have he:=congrArg (fun y=>toNativeSite y j) h
  simpa [toNativeSite,actualOldNativeCenteredRoot432,physicalParent,fromNativeSiteCoord] using he

theorem actualOldNativeIdentityPatchFineWeakRadius432(hL:0<L)(hNM:N.val=L*M.val)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀e,(D e).rootL=fineCenter L hL hNM e.1)
    (B:ℕ)(hB:4*(L-1)≤B)(hD:∀e,actualOldRecordTreePatchRadius432 (D e)≤B)
    (i:ActualOldOrdinaryNativeCol432 N)(f:RegisteredFace N.val)(c:Fin 3)
    (hf:(idH,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 hL hNM D idH i.1)
    (e:Link N.val)
    (he':e∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))):
    dist (nativeCenteredParent (m:=M.val) L i.1.1) (nativeCenteredParent (m:=M.val) L e.1)≤(48*B+16:ℝ):=by
  classical
  let x:=actualOldNativeCenteredRoot432 L hL hNM i.1.1
  have hxm:nativeCenteredParent (m:=M.val) L x=nativeCenteredParent L i.1.1:=
    actualOldNativeCenteredRootParentIdentity432 hL hNM i.1.1
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hf
  let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
  have hb:(D b).rootL=x:=by rw [hRootL];rfl
  have hface:actualOldNativeReach432 x f.1 (48*B+12):=by
    by_cases hc:crosses L i.1.1 i.1.2
    · have hi:(idH,.inl (f,0,c))∈actualOldIdentityCrossingPatchRows432 idH k
          (actualOldNativeLocalRegisteredFaceBank432 (D b).rootL
            (12*actualOldRecordTreePatchRadius432 (D b)+1)) b:=by
        simpa [actualOldNativeSelectedPhysicalRowPatch432,hc,b] using hk
      rcases Finset.mem_insert.mp hi with hbad|hm
      · cases hbad
      · obtain ⟨f',hf',heq⟩:=Finset.mem_map.mp hm
        have hff:f'=f:=by
          have hh:=congrArg (fun r:ActualOldIdentityInputRow432 N M H=>match r.2 with | .inl (f,_,_)=>some f | .inr _=>none) heq
          simpa [actualOldIdentityFineRowEmbed432] using hh
        subst f'
        have hr:=actualOldNativeRegisteredFaceBankBaseReach432 (D b).rootL
          (12*actualOldRecordTreePatchRadius432 (D b)+1) f hf'
        rw [hb] at hr
        exact actualOldNativeReachMonotone432 _ _ _ _ hr (by have hh:=hD b;omega)
    · have hi:(idH,.inl (f,0,c))∈actualOldIdentityFinePatchRows432 (M:=M) idH k
          (actualOldNativeLocalRegisteredFaceBank432 x (12*(4*(L-1))+1)):=by
        simpa [actualOldNativeSelectedPhysicalRowPatch432,hc,b,x] using hk
      obtain ⟨f',hf',heq⟩:=Finset.mem_map.mp hi
      have hff:f'=f:=by
        have hh:=congrArg (fun r:ActualOldIdentityInputRow432 N M H=>match r.2 with | .inl (f,_,_)=>some f | .inr _=>none) heq
        simpa [actualOldIdentityFineRowEmbed432] using hh
      subst f'
      exact actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeRegisteredFaceBankBaseReach432 x _ f hf') (by omega)
  have hread:actualOldNativeReach432 f.1 e.1 4:=
    (actualOldDirectFaceReadReach432 f e (List.mem_toFinset.mpr he')).1
  have hall:=actualOldNativeReachTrans432 x f.1 e.1 (48*B+12) 4 hface hread
  rw [←hxm]
  exact (actualOldNativeParentReachDist432 L hNM x e.1 _ hall).trans (by push_cast;ring_nf;exact le_rfl)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeIdentityPatchFineWeakRadius432
