import ActualOldDirectDQCrossingRead432
import ActualOldRawSignedPathTransport432
import B7ActualOldOrdinarySharedReferenceTable432

/-! Actual ordinary old DQ physical signed read roster has a true
crossing. The zero-offset sample connects the two real fine centers;
odd centered physical parent is equivariant under the same signed
stored-link map, with negative endpoint order reversed. No extra
hard2 factor and no independent root path. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

theorem actualOldSignedNativeCoordInjective432(h:H):
    Function.Injective (actualOldNativeSignedCoord432 (m:=M.val) h):=by
  intro x y he
  funext i
  have hi:=congrFun he (h.1 i)
  by_cases hs:h.2 i <;> simpa [actualOldNativeSignedCoord432,hs] using hi

theorem actualOldPhysicalParentEqNative432(L:ℕ)(x y:Site N.val):
    physicalParent (m:=M.val) L x=physicalParent L y ↔
      nativeCenteredParent (m:=M.val) L x=nativeCenteredParent L y:=by
  constructor
  · intro he
    have h:=congrArg toNativeSite he
    simpa [physicalParent,fromNativeSiteCoord] using h
  · intro he
    simp [physicalParent,he]

theorem actualOldSignedStoredCrossing432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (hodd:2*((L-1)/2)=L-1)(cut:Paper.Lattice N)(h:H)(e:Link N.val)
    (hc:physicalParent (m:=M.val) L e.1≠physicalParent L (advance e.1 e.2)):
    let f:=actualOldOrdinarySignedNativeStored432 cut h e
    physicalParent (m:=M.val) L f.1≠physicalParent L (advance f.1 f.2):=by
  intro f hSame
  let sx:=actualOldSignedNativeOrientedStart432 cut h e.1
  let sy:=actualOldSignedNativeOrientedStart432 cut h (advance e.1 e.2)
  have hAxis:f.2=h.1 e.2:=actualOldSignedNativeStoredAxis432 cut h e
  have hBase:=actualOldSignedNativeStoredStart432 cut h e
  have hStep:=actualOldSignedNativePositiveEnd432 cut h e.1 e.2
  change sy=stepEnd sx (actualOldSignedPathStep432 h (.inl e.2)) at hStep
  have hParents:physicalParent (m:=M.val) L sx=physicalParent L sy:=by
    by_cases hs:h.2 e.2
    · have hb:f.1=sx:=by simpa [f,sx,hs] using hBase
      have he:advance f.1 f.2=sy:=by
        rw [hb,hAxis]
        simpa [actualOldSignedPathStep432,hs,stepEnd] using hStep.symm
      simpa [hb,he] using hSame
    · have hb:f.1=retreat sx (h.1 e.2):=by
        apply (siteEquiv N cut).injective
        have hh:=hBase
        simp only [hs,if_false] at hh
        change f.1=_ at hh
        rw [hh,Equiv.apply_symm_apply]
        have he:=advance_equal N cut (retreat sx (h.1 e.2)) (h.1 e.2)
        rw [advance_retreat] at he
        rw [he]
        abel
      have he:f.1=sy:=by
        rw [hb]
        simpa [actualOldSignedPathStep432,hs,stepEnd] using hStep.symm
      have hend:advance f.1 f.2=sx:=by rw [hb,hAxis,advance_retreat]
      simpa [he,hend] using hSame.symm
  have hN: nativeCenteredParent (m:=M.val) L sx=nativeCenteredParent L sy:=
    (actualOldPhysicalParentEqNative432 L sx sy).1 hParents
  dsimp [sx,sy] at hN
  rw [actualOldSignedNativeCenteredParent432 L hL hNM hodd cut h,
    actualOldSignedNativeCenteredParent432 L hL hNM hodd cut h] at hN
  exact hc ((actualOldPhysicalParentEqNative432 L _ _).2
    (actualOldSignedNativeCoordInjective432 h hN))

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

theorem actualOldSharedDQPhysicalCrossingRead432(hodd:2*((step.L-1)/2)=step.L-1)
    (hM:1<M.val)(h:H)(b:Link M.val):
    ∃e∈T.physicalDQReads h b,physicalParent (m:=M.val) step.L e.1≠
      physicalParent step.L (advance e.1 e.2):=by
  let D:=T.bond h b
  have hroot:physicalParent (m:=M.val) step.L D.rootR≠physicalParent step.L D.rootL:=by
    change physicalParent step.L (fineCenter step.L step.hL hNM (advance b.1 b.2))≠
      physicalParent step.L (fineCenter step.L step.hL hNM b.1)
    rw [fineCenterParent,fineCenterParent]
    intro he
    have hc:=congrArg (fun x=>actualOldNativeCoord432 x b.2) he
    rw [actualOldNativeCoordAdvance432] at hc
    simp at hc
    have hz:(1:ZMod M.val)=0:=add_left_cancel (by simpa using hc)
    have hv:=congrArg ZMod.val hz
    simpa [ZMod.val_one,Nat.mod_eq_of_lt hM] using hv
  obtain ⟨e,he,hc⟩:=actualOldDirectDQCrossingRead432 D step.hL hroot
  let f:=actualOldOrdinarySignedNativeStored432 cutF h e
  refine ⟨f,?_ ,?_⟩
  · exact Finset.mem_image.mpr ⟨e,he,rfl⟩
  · exact actualOldSignedStoredCrossing432 step.L step.hL hNM hodd cutF h e hc

end
end Step17Source.Occupied.Marked
