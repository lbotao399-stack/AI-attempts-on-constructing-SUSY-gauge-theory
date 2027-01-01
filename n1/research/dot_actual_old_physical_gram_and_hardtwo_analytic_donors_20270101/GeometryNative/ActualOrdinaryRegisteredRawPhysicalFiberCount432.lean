import ActualOrdinaryRegisteredRawCenteredCoordinate432
import ActualOrdinaryA0OriginalNativeCenteredRootHit432

/-! Exact shifted raw mixed-row geometric hit count corresponding
to the original registered residue/parent. This is geometry and
NOT an A0 coefficient substitution into M_f. The physical numerical
consumer must use its own actual coefficient and field role. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

theorem actualOldRawRegisteredSameResidueRoute432(x y:Site N.val)(z:LiftVector)
    (h:actualA0OriginalNativeRegisteredResidue432 step x=
      actualA0OriginalNativeRegisteredResidue432 step y):
    actualA0OriginalNativeRawRegisteredRoute432 step x z=
      actualA0OriginalNativeRawRegisteredRoute432 step y z:=by
  unfold actualA0OriginalNativeRawRegisteredRoute432
  rw [h]

include hNM

/-- Fixed physical read, distinct hit sources counted once. -/
theorem actualOldRawRegisteredPhysicalRootHitCard432(q:Link N.val)(z:LiftVector):
    ((Finset.univ:Finset (Site N.val)).filter
      (fun x=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step x z)).card≤
      step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L):=by
  classical
  let Q:Finset (Site N.val):=Finset.univ.filter
    (fun x=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step x z)
  let H:=step.L*actualOrdinaryEllCoverLength432 z+4*step.L
  have hMem (x:Q):q∈actualA0OriginalNativeRawRegisteredRouteReads432 step x.val z:=
    (Finset.mem_filter.mp x.property).2
  let idx (x:Q):ℕ:=Classical.choose (List.mem_iff_getElem.mp (hMem x))
  have hIdx (x:Q):∃h:idx x<(actualA0OriginalNativeRawRegisteredRouteReads432 step x.val z).length,
      (actualA0OriginalNativeRawRegisteredRouteReads432 step x.val z)[idx x]=q:=
    Classical.choose_spec (List.mem_iff_getElem.mp (hMem x))
  have hBound (x:Q):idx x<H:=(Classical.choose (hIdx x)).trans_le
    (actualA0OriginalNativeRawRegisteredRouteReadLength432 step hNM x.val z)
  let f:Q→HistAlias step.L×Fin H:=fun x=>
    (actualA0OriginalNativeRegisteredResidue432 step x.val,⟨idx x,hBound x⟩)
  have hF:Function.Injective f:=by
    intro x y hf
    have hr:=congrArg Prod.fst hf
    have hi:idx x=idx y:=congrArg (fun u=>u.2.val) hf
    have hp:=actualOldRawRegisteredSameResidueRoute432 step x.val y.val z hr
    apply Subtype.ext
    obtain ⟨hx,hxe⟩:=hIdx x
    obtain ⟨hy,hye⟩:=hIdx y
    apply actualA0OriginalNativeRouteReadIndexInj432 (actualA0OriginalNativeRawRegisteredRoute432 step x.val z) (idx x)
    · exact hxe.trans (by simpa [←hp,←hi,actualA0OriginalNativeRawRegisteredRouteReads432] using hye.symm)
  have hc:=Fintype.card_le_of_injective f hF
  rw [Fintype.card_coe] at hc
  simpa [Q,H,Fintype.card_prod,Fintype.card_fin,HistAlias,Fintype.card_fun] using hc

/-- Shifted registered raw parent/physical residue together identify
the same original native fine site, even when the coordinate shift
crosses the periodic seam. -/
theorem actualOldRawRegisteredPhysicalParentResidueInj432(x y:Site N.val)
    (hp:actualA0OriginalNativeRegisteredParent432 (M:=M) step x=
      actualA0OriginalNativeRegisteredParent432 (M:=M) step y)
    (hr:actualA0OriginalNativeRegisteredResidue432 step x=
      actualA0OriginalNativeRegisteredResidue432 step y):x=y:=by
  have hp':actualA0NativeStationaryParent432 (M:=M) step
      (actualA0NativeRegisteredCoordinateShift432 step (actualA0OriginalNativeSiteCoord432 x))=
    actualA0NativeStationaryParent432 (M:=M) step
      (actualA0NativeRegisteredCoordinateShift432 step (actualA0OriginalNativeSiteCoord432 y)):=by
    simpa only [actualA0NativeRegisteredCoordinateParent432 step hNM,←actualA0OriginalNativeRegisteredParentEq432] using hp
  have hr':actualA0PhysicalResidueDigit432 step
      (actualA0NativeRegisteredCoordinateShift432 step (actualA0OriginalNativeSiteCoord432 x))=
    actualA0PhysicalResidueDigit432 step
      (actualA0NativeRegisteredCoordinateShift432 step (actualA0OriginalNativeSiteCoord432 y)):=by
    simpa only [actualA0NativeRegisteredCoordinateResidue432 step hNM,←actualA0OriginalNativeRegisteredResidueEq432] using hr
  have h:=actualA0NativePhysicalResidueInjectiveOnParent432 step hNM _ _ hp' hr'
  have he:actualA0OriginalNativeSiteCoord432 x=actualA0OriginalNativeSiteCoord432 y:=by
    funext k
    exact add_right_cancel (congrFun h k)
  rw [←actualA0OriginalNativeSiteCoordInv432 x,←actualA0OriginalNativeSiteCoordInv432 y,he]

theorem actualOldRawRegisteredPhysicalFineSourceCard432(y:A0NativeSite432 M)(z:LiftVector):
    ((Finset.univ:Finset (Site N.val)).filter
      (fun x=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=y k)).card≤
      step.L^4:=by
  classical
  let Q:Finset (Site N.val):=Finset.univ.filter
    (fun x=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=y k)
  have hInj:Set.InjOn (actualA0OriginalNativeRegisteredResidue432 step)
      (↑Q:Set (Site N.val)):=by
    intro x hx y' hy hr
    apply actualOldRawRegisteredPhysicalParentResidueInj432 step hNM x y' _ hr
    funext k
    exact add_right_cancel (((Finset.mem_filter.mp hx).2 k).trans
      ((Finset.mem_filter.mp hy).2 k).symm)
  have hc:=Finset.card_le_card_of_injOn (actualA0OriginalNativeRegisteredResidue432 step)
    (fun _ _=>Finset.mem_univ _) hInj
  simpa [Q,HistAlias,Fintype.card_fun] using hc

omit hNM

/-- One native raw registered coarse endpoint for every actual lift
z. The true positive fine endpoint and output fiber count come
before any choice of symbol. -/
theorem actualOldRawRegisteredPhysicalCoarseTargetCard432(x:Site N.val)(z:LiftVector):
    ((Finset.univ:Finset (Site M.val)).filter
      (fun y=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k)).card=1:=by
  classical
  let y:=actualA0OriginalNativeSiteOfCoord432
    (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val))
  have he (v:Site M.val):
      (∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 v k)↔v=y:=by
    constructor
    · intro h
      rw [←actualA0OriginalNativeSiteCoordInv432 v]
      unfold y
      congr 1
      funext k
      exact (h k).symm
    · rintro rfl
      rw [show actualA0OriginalNativeSiteCoord432 y=
        (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)) from
          actualA0OriginalNativeCoordSite432 _]
      exact fun _=>rfl
  have hh:((Finset.univ:Finset (Site M.val)).filter
      (fun v=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 v k))={y}:=by ext v;simp [he]
  rw [hh,Finset.card_singleton]

omit hNM in
theorem actualOldRawRegisteredPhysicalCoarseFiberCard432
    {B:Type}[Fintype B](x:Site N.val)(z:LiftVector):
    ((Finset.univ:Finset (Site M.val×B)).filter
      (fun y=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y.1 k)).card=Fintype.card B:=by
  classical
  have he:((Finset.univ:Finset (Site M.val×B)).filter
      (fun y=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y.1 k))=
      ((Finset.univ:Finset (Site M.val)).filter
      (fun y=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k))×ˢ(Finset.univ:Finset B):=by ext y; simp
  rw [he,Finset.card_product,actualOldRawRegisteredPhysicalCoarseTargetCard432,one_mul,Finset.card_univ]

include hNM

theorem actualOldRawRegisteredPhysicalFineFiberCard432
    {B:Type}[Fintype B](y:Site M.val)(z:LiftVector):
    ((Finset.univ:Finset (Site N.val×B)).filter
      (fun x=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x.1 k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k)).card≤step.L^4*Fintype.card B:=by
  classical
  have he:((Finset.univ:Finset (Site N.val×B)).filter
      (fun x=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x.1 k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k))=
      ((Finset.univ:Finset (Site N.val)).filter
      (fun x=>∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k))×ˢ(Finset.univ:Finset B):=by ext x; simp
  rw [he,Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_right _ (actualOldRawRegisteredPhysicalFineSourceCard432 step hNM _ z)

theorem actualOldRawRegisteredPhysicalHitFiberCard432
    {A B:Type}[Fintype A][Fintype B](q:Link N.val)(z:LiftVector):
    ((Finset.univ:Finset (Site N.val×A×B)).filter
      (fun x=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step x.1 z)).card≤
        step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L)*(Fintype.card A*Fintype.card B):=by
  classical
  have he:((Finset.univ:Finset (Site N.val×A×B)).filter
      (fun x=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step x.1 z))=
      ((Finset.univ:Finset (Site N.val)).filter
      (fun x=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step x z))×ˢ(Finset.univ:Finset (A×B)):=by
    ext x; simp
  rw [he,Finset.card_product,Finset.card_univ,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (actualOldRawRegisteredPhysicalRootHitCard432 step hNM q z)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredPhysicalRootHitCard432
#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredPhysicalParentResidueInj432
#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredPhysicalFineSourceCard432

#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredPhysicalCoarseFiberCard432
#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredPhysicalFineFiberCard432
#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredPhysicalHitFiberCard432
