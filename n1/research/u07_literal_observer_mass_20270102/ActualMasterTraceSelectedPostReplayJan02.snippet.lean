/- Insert in direct master after TracePostOuterLocal and before
TraceWeightedLocal. Whole actual radial fill is identical at
each real s, not merely a selected profile or one endpoint.
Source candidate (complete native compiler replay pending). -/

theorem actualExplicitMasterTracePostShortLengthJan02(k:Key)
    (h:actualExplicitMasterPostShortRoleJan02 (postKey k)=true):
    actualExplicitMasterPostLengthEligibleJan02 k=true:=by
  unfold actualExplicitMasterPostShortRoleJan02 at h
  unfold actualExplicitMasterPostLengthEligibleJan02
  split at h
  · assumption
  · contradiction

theorem actualExplicitMasterTracePostRadialFineLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (k:Key)(hk:k∈σ.members)(hs:actualExplicitMasterPostLengthEligibleJan02 k=true)
    (s:ℝ):
    actualExplicitMasterPostRadialFineJan02 anchor σ (postKey k) z s=
      actualExplicitMasterPostRadialFineJan02 anchor σ (postKey k) z' s:=by
  funext e
  unfold actualExplicitMasterPostRadialFineJan02 actualCorrectedPostRadialFineJan02
  congr 1
  apply congrArg actualFrameExpGroup
  funext c
  by_cases he:e∈(actualExplicitMasterPostHullRoleJan02 (postKey k)).fine
  · simp only [he,if_true]
    congr 1
    unfold actualCOuterRotatedFineA
    apply Finset.sum_congr rfl
    intro d _
    rw [actualExplicitMasterTraceHeldVectorLocalJan02 anchor σ ls z z' h e
      (actualExplicitMasterTracePostProtectedFineJan02 anchor σ ls k hk hs he) d]
  · simp [he]

theorem actualExplicitMasterTracePostGraphRadialLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (k:Key)(hk:k∈σ.members)(i j:NS)(p:DMn.shape.Path i j)
    (hkey:postKey k=some (.inl ⟨i,j,p⟩))
    (hs:actualExplicitMasterPostLengthEligibleJan02 k=true):
    actualExplicitMasterPostGraphRadialEntryJan02 anchor σ i j p z=
      actualExplicitMasterPostGraphRadialEntryJan02 anchor σ i j p z':=by
  funext s wave
  have hu:=actualExplicitMasterTracePostRadialFineLocalJan02 anchor σ ls z z' h k hk hs s
  rw [hkey] at hu
  unfold actualExplicitMasterPostGraphRadialEntryJan02
  rw [hu]

theorem actualExplicitMasterTracePostScalarRadialLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (k:Key)(hk:k∈σ.members)(i:NS)(p:SLMn.shape.Path i i)
    (hkey:postKey k=some (.inr ⟨i,p⟩))
    (hs:actualExplicitMasterPostLengthEligibleJan02 k=true):
    actualExplicitMasterPostScalarRadialEntryJan02 anchor σ i p z=
      actualExplicitMasterPostScalarRadialEntryJan02 anchor σ i p z':=by
  funext s wave
  have hu:=actualExplicitMasterTracePostRadialFineLocalJan02 anchor σ ls z z' h k hk hs s
  rw [hkey] at hu
  -- Original filled scalar reuses the same U and W, contour pair,
  -- keep/shape and six-leaf sums. Unfold them until U is exposed;
  -- now whole input field equality transports the dependent path.
  unfold actualExplicitMasterPostScalarRadialEntryJan02
  rcases p with p|p
  · simp only [actualExplicitMasterPostFilledScalarJan02,actualExplicitMasterPostFilledScalarShapeJan02,
      actualExplicitMasterPostFilledLogJan02,actualExplicitMasterPostFilledLogShapeJan02,
      actualExplicitMasterPostFillLogKeepJan02,actualExplicitMasterPostFillLogKeepEquivJan02,
      actualExplicitMasterPostFillLogIsoJan02]
    rw [hu]
  · rfl

theorem actualExplicitMasterTracePostGraphGradeLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (k:Key)(hk:k∈σ.members)(i j:NS)(p:DMn.shape.Path i j)
    (hkey:postKey k=some (.inl ⟨i,j,p⟩))
    (hraw:actualExplicitMasterPostShortRoleJan02 (postKey k)=false→
      (actualExplicitMasterClassPostGraphRawJan02 anchor σ).coeff z i j p=
      (actualExplicitMasterClassPostGraphRawJan02 anchor σ).coeff z' i j p):
    (actualExplicitMasterClassPostGraphJan02 anchor σ).coeff z i j p=
      (actualExplicitMasterClassPostGraphJan02 anchor σ).coeff z' i j p:=by
  unfold actualExplicitMasterClassPostGraphJan02 actualExplicitMasterClassPostGraphGradedJan02
  by_cases hs:actualExplicitMasterPostShortRoleJan02 (postKey k)=true
  · have hl:=actualExplicitMasterTracePostShortLengthJan02 k hs
    have hr:=actualExplicitMasterTracePostGraphRadialLocalJan02 anchor σ ls z z' h k hk i j p hkey hl
    have hp:=actualExplicitMasterTracePostOuterLocalJan02 anchor σ ls z z' h k hk hl
    rw [hkey] at hs hp
    simp only [hs,if_true]
    rw [hr,hp]
  · have hr:=hraw (Bool.eq_false_iff.mpr hs)
    have hp:=actualExplicitMasterTracePostHardLocalJan02 anchor σ ls z z' h k hk
    rw [hkey] at hs hp
    simp only [hs,if_false]
    rw [hp,hr]

theorem actualExplicitMasterTracePostScalarGradeLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (k:Key)(hk:k∈σ.members)(i:NS)(p:SLMn.shape.Path i i)
    (hkey:postKey k=some (.inr ⟨i,p⟩))
    (hraw:actualExplicitMasterPostRegularCandidateRoleJan02 (postKey k)=false∨
      actualExplicitMasterPostShortRoleJan02 (postKey k)=false→
      (actualExplicitMasterClassPostScalarRawJan02 anchor σ).coeff z i i p=
      (actualExplicitMasterClassPostScalarRawJan02 anchor σ).coeff z' i i p):
    (actualExplicitMasterClassPostScalarJan02 anchor σ).coeff z i i p=
      (actualExplicitMasterClassPostScalarJan02 anchor σ).coeff z' i i p:=by
  unfold actualExplicitMasterClassPostScalarJan02 actualExplicitMasterClassPostScalarGradedJan02
  simp only [dif_pos rfl,cast_eq]
  by_cases hc:actualExplicitMasterPostRegularCandidateRoleJan02 (postKey k)=false
  · have hr:=hraw (Or.inl hc)
    rw [hkey] at hc
    simp only [hc,if_true]
    exact hr
  · by_cases hs:actualExplicitMasterPostShortRoleJan02 (postKey k)=true
    · have hl:=actualExplicitMasterTracePostShortLengthJan02 k hs
      have hr:=actualExplicitMasterTracePostScalarRadialLocalJan02 anchor σ ls z z' h k hk i p hkey hl
      have hp:=actualExplicitMasterTracePostOuterLocalJan02 anchor σ ls z z' h k hk hl
      rw [hkey] at hc hs hp
      simp only [hc,if_false,hs,if_true]
      rw [hr,hp]
    · have hr:=hraw (Or.inr (Bool.eq_false_iff.mpr hs))
      have hp:=actualExplicitMasterTracePostHardLocalJan02 anchor σ ls z z' h k hk
      rw [hkey] at hc hs hp
      simp only [hc,if_false,hs]
      rw [hp,hr]

/-- Exact original ordered D/SL exterior product. Only long/failed
or original regional raw path coefficient comparisons remain;
short equality above is supplied by the whole fixed-hull fill. -/
theorem actualExplicitMasterTracePostProductLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hGraph:∀k∈σ.members,∀i j (p:DMn.shape.Path i j),postKey k=some (.inl ⟨i,j,p⟩)→
      actualExplicitMasterPostShortRoleJan02 (postKey k)=false→
      (actualExplicitMasterClassPostGraphRawJan02 anchor σ).coeff z i j p=
        (actualExplicitMasterClassPostGraphRawJan02 anchor σ).coeff z' i j p)
    (hScalar:∀k∈σ.members,∀i (p:SLMn.shape.Path i i),postKey k=some (.inr ⟨i,p⟩)→
      actualExplicitMasterPostRegularCandidateRoleJan02 (postKey k)=false∨
        actualExplicitMasterPostShortRoleJan02 (postKey k)=false→
      (actualExplicitMasterClassPostScalarRawJan02 anchor σ).coeff z i i p=
        (actualExplicitMasterClassPostScalarRawJan02 anchor σ).coeff z' i i p):
    actualExplicitMasterLocalPhysicalPostJan02 anchor σ z=
      actualExplicitMasterLocalPhysicalPostJan02 anchor σ z':=by
  unfold actualExplicitMasterLocalPhysicalPostJan02 actualExplicitProjectedPostProductJan02
  rw [List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro k hk
  have hmem:k∈σ.members:=(List.mem_filter.mp hk).2
  change actualOldSelectedPostRoleValue432 _ _ 1 z (postKey k)=
    actualOldSelectedPostRoleValue432 _ _ 1 z' (postKey k)
  cases hp:postKey k with
  | none=>rfl
  | some r=>
    cases r with
    | inl p=>
      rcases p with ⟨i,j,p⟩
      have he:=actualExplicitMasterTracePostGraphGradeLocalJan02 anchor σ ls z z' h
        k hmem i j p hp (hGraph k hmem i j p hp)
      simp [actualOldSelectedPostRoleValue432,actualPostGraphWeightedOccurrence,
        ActualHeldPathFamily.at,he]
    | inr p=>
      rcases p with ⟨i,p⟩
      have he:=actualExplicitMasterTracePostScalarGradeLocalJan02 anchor σ ls z z' h
        k hmem i p hp (hScalar k hmem i p hp)
      simp [actualOldSelectedPostRoleValue432,actualClosedScalarOccurrence,
        ActualHeldPathFamily.at,he]
