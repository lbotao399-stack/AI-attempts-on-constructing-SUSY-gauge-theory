import ActualEmittedWindowMaskQueriesJan02

/-! Exact set additivity of the actual original own-window
mask query closure. This is the genuine skeleton Raw/Z
support query (possibly colour-saturated for structural
closure); NOT a statement that the actual covariance
operator, Gaussian law or numerical Used is additive.
Useful for proving the actual minimal mandatory+identity
outside-B footprint from its actual per-occurrence unions,
rather than a coarse sufficient enlarged-radius exclusion. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}{I J:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(w:Windows J (Link N.val×Fin 3))
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>Link N.val×Fin 3
local notation "Y"=>NativeSite M.val
variable (raw0 raw1:Finset (Link N.val))(z0 z1:Finset J)

theorem actualIntrinsicStructuralColorSaturationUnionJan02:
    actualOldUsedColorSaturated432 w (raw0∪raw1) (z0∪z1)=
      actualOldUsedColorSaturated432 w raw0 z0∪actualOldUsedColorSaturated432 w raw1 z1:=by
  classical
  ext i
  simp only [Finset.mem_union,actualOldUsedColorSaturationMem432]
  constructor
  · rintro ((h|h)|⟨j,(h|h),he⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨j,h,he⟩)
    · exact Or.inr (Or.inr ⟨j,h,he⟩)
  · rintro ((h|⟨j,h,he⟩)|(h|⟨j,h,he⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨j,Or.inl h,he⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨j,Or.inr h,he⟩

/-- Every possible row queried by a union of columns belongs
to at least one of the two original possible row rosters.
No numerical zero pruning or selection predicate required. -/
theorem actualIntrinsicPossibleRowQueryUnionJan02(Q0 Q1:Finset Col):
    (Finset.univ.filter (fun a:Row=>∃q∈Q0∪Q1,
      q.1∈actualOldAffinePotentialPhysical432 T R a))=
      (Finset.univ.filter (fun a:Row=>∃q∈Q0,
        q.1∈actualOldAffinePotentialPhysical432 T R a))∪
      (Finset.univ.filter (fun a:Row=>∃q∈Q1,
        q.1∈actualOldAffinePotentialPhysical432 T R a)):=by
  classical
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨q,(hq|hq),h⟩
    · exact Or.inl ⟨q,hq,h⟩
    · exact Or.inr ⟨q,hq,h⟩
  · rintro (⟨q,hq,h⟩|⟨q,hq,h⟩)
    · exact ⟨q,Or.inl hq,h⟩
    · exact ⟨q,Or.inr hq,h⟩

theorem actualIntrinsicWindowMaskLinksUnionJan02:
    actualEmittedWindowMaskLinksJan02 T R w (raw0∪raw1) (z0∪z1)=
      actualEmittedWindowMaskLinksJan02 T R w raw0 z0∪
      actualEmittedWindowMaskLinksJan02 T R w raw1 z1:=by
  classical
  unfold actualEmittedWindowMaskLinksJan02
  dsimp only
  rw [actualIntrinsicStructuralColorSaturationUnionJan02,Finset.biUnion_union,
    actualIntrinsicPossibleRowQueryUnionJan02 T R,Finset.image_union,Finset.biUnion_union]
  ac_rfl

variable (r:ℝ)
theorem actualIntrinsicWindowMaskBallUnionJan02:
    actualEmittedWindowMaskBallJan02 T R w r (raw0∪raw1) (z0∪z1)=
      actualEmittedWindowMaskBallJan02 T R w r raw0 z0∪
      actualEmittedWindowMaskBallJan02 T R w r raw1 z1:=by
  unfold actualEmittedWindowMaskBallJan02
  rw [actualIntrinsicWindowMaskLinksUnionJan02,Finset.biUnion_union]

variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)

/-- Actual reverse typed incidence is exactly union-additive.
Added hulls are never recursively queried. -/
theorem actualIntrinsicReverseSeedLabelsUnionJan02(P Q:Finset Y):
    actualCReverseSeedLabels X step.L (id:Y→Y) (P∪Q)=
      actualCReverseSeedLabels X step.L (id:Y→Y) P∪
      actualCReverseSeedLabels X step.L (id:Y→Y) Q:=by
  classical
  ext s
  simp only [actualCReverseSeedLabels_mem,Finset.mem_union]
  constructor
  · rintro ⟨y,hy,(h|h)⟩
    · exact Or.inl ⟨y,hy,h⟩
    · exact Or.inr ⟨y,hy,h⟩
  · rintro (⟨y,hy,h⟩|⟨y,hy,h⟩)
    · exact ⟨y,hy,Or.inl h⟩
    · exact ⟨y,hy,Or.inr h⟩

theorem actualIntrinsicWindowMaskSeedsUnionJan02:
    actualEmittedWindowMaskSeedsJan02 T R w X r (raw0∪raw1) (z0∪z1)=
      actualEmittedWindowMaskSeedsJan02 T R w X r raw0 z0∪
      actualEmittedWindowMaskSeedsJan02 T R w X r raw1 z1:=by
  unfold actualEmittedWindowMaskSeedsJan02
  rw [actualIntrinsicWindowMaskBallUnionJan02,actualIntrinsicReverseSeedLabelsUnionJan02]

theorem actualIntrinsicWindowMaskTagsUnionJan02:
    actualEmittedWindowMaskTagsJan02 T R w (raw0∪raw1) (z0∪z1)=
      actualEmittedWindowMaskTagsJan02 T R w raw0 z0∪
      actualEmittedWindowMaskTagsJan02 T R w raw1 z1:=by
  classical
  unfold actualEmittedWindowMaskTagsJan02 actualCPhysicalTreeTagReads
  rw [actualIntrinsicWindowMaskLinksUnionJan02,Finset.filter_union,Finset.image_union]

theorem actualIntrinsicWindowMaskSupportUnionJan02:
    actualEmittedWindowMaskSupportJan02 T R w X r (raw0∪raw1) (z0∪z1)=
      actualEmittedWindowMaskSupportJan02 T R w X r raw0 z0∪
      actualEmittedWindowMaskSupportJan02 T R w X r raw1 z1:=by
  classical
  unfold actualEmittedWindowMaskSupportJan02
  rw [actualIntrinsicWindowMaskBallUnionJan02,actualIntrinsicWindowMaskSeedsUnionJan02,
    actualIntrinsicWindowMaskTagsUnionJan02,Finset.biUnion_union,Finset.image_union]
  ac_rfl

theorem actualIntrinsicWindowMaskHeldUnionJan02:
    (actualEmittedWindowMaskPacketJan02 T R w r (raw0∪raw1) (z0∪z1)).held=
      (actualEmittedWindowMaskPacketJan02 T R w r raw0 z0).held∪
      (actualEmittedWindowMaskPacketJan02 T R w r raw1 z1).held:=by
  unfold actualEmittedWindowMaskPacketJan02
  dsimp only
  rw [actualIntrinsicWindowMaskBallUnionJan02,Finset.biUnion_union]

end
end Step17Source.Occupied.Marked
