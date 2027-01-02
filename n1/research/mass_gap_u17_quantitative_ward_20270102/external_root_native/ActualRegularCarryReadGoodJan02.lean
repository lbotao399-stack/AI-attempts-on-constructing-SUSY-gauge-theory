import ActualOldRegisteredAffineStructuralReads432
import ActualOldNativeGoodCarryCandidates432
import ActualOldSignedPhysicalBoundarySet432
import ActualOldSignedNativeGroupFaceRead432

/-! The actual affine offset already includes every carry candidate's
complete physical relaxed-selector reads. This source uses the
original packet, including negative tests; no extra rows or field
callback. The final physical held-read subset and actual good(Y)
are supplied by the installed final local registry. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSelectorCut851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualRepairMarkHaloLocality851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C"=>RegisteredFace M.val
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "Row"=>ActualOldAllChannelInputRow432 N M

/-- Candidate set is exactly the same original structural M cut;
the two carry components have identical potential support. -/
theorem actualRegularCarryCandidateComponentJan02
    (step:ActualOrdinaryHistoryStep)(R:ℕ)(a:InputRow F B)(q:CC C)
    (hq:q∈actualOldNativeGoodCarryCandidates432 step R a)(i:Fin 2):
    actualOldMStructural432 step R a (q.1,i,q.2.2):=by
  classical
  rcases a with a|a
  · simpa [actualOldNativeGoodCarryCandidates432,actualOldMStructural432,
      actualOldMixedPossible432] using hq
  · simpa [actualOldNativeGoodCarryCandidates432,actualOldMStructural432,
      actualOldSameLevelPossible432] using hq

theorem actualRegularCarryCandidateFaceReadsJan02
    (step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)
    (a:InputRow F B)(q:CC C)
    (hq:q∈actualOldNativeGoodCarryCandidates432 step R a):
    actualOldRegisteredFaceReads432 q.1⊆
      (actualOldPullRead432 step R tc rsel a).coarse:=by
  classical
  intro e he
  let p:CC C:=(q.1,0,q.2.2)
  have hp:actualOldMStructural432 step R a p:=
    actualRegularCarryCandidateComponentJan02 step R a q hq 0
  unfold actualOldPullRead432 actualOldReadBiUnion432
  apply Finset.mem_biUnion.mpr
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
  simp only [actualOldReadUnion432,Finset.mem_union]
  right
  simp [actualOldCarryRead432,actualOldReadUnion432,actualOldCoarseFacePacket432,p,he]

theorem actualRegularCarryCandidateRelaxedReadsJan02
    (step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)
    (a:InputRow F B)(q:CC C)
    (hq:q∈actualOldNativeGoodCarryCandidates432 step R a):
    actualOldSelectorTestReads432 tc rsel q.1⊆
      (actualOldPullRead432 step R tc rsel a).coarse:=by
  classical
  intro e he
  let p:CC C:=(q.1,1,q.2.2)
  have hp:actualOldMStructural432 step R a p:=
    actualRegularCarryCandidateComponentJan02 step R a q hq 1
  unfold actualOldPullRead432 actualOldReadBiUnion432
  apply Finset.mem_biUnion.mpr
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
  simp only [actualOldReadUnion432,Finset.mem_union]
  right
  simp [actualOldCarryRead432,actualOldReadUnion432,p,he]

/-- Exact same four stored positive edges in these two tracked
registered read dispatchers. -/
theorem actualRegularRegisteredFaceBoundaryJan02(p:C):
    actualOldRegisteredFaceReads432 p=actualOldCoarseBoundarySet432 p:=by
  classical
  ext e
  constructor
  · intro he
    simp only [actualOldRegisteredFaceReads432,rawFaceReads,Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with he|he|he|he
    · subst e
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · subst e
      exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · subst e
      exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    · subst e
      exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
  · intro he
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp he
    fin_cases k <;> simp [actualOldRegisteredFaceReads432,rawFaceReads,
      actualOldCoarseBoundaryRead432]

/-- Each queried signed registered face has its physical lower
corner represented by an actual signed stored boundary edge. -/
theorem actualRegularSignedFaceLowerReadJan02(cut:Paper.Lattice M)(h:H)(p:C):
    ∃e∈actualOldRegisteredFaceReads432 p,
      (actualOldOrdinarySignedNativeStored432 cut h e).1=
        (actualOldSignedNativeFace432 cut h p).1:=by
  classical
  let q:=actualOldSignedNativeFace432 cut h p
  have hq:(q.1,orderedFaceAxis q.2 0)∈actualOldCoarseBoundarySet432 q:=by
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp [actualOldCoarseBoundaryRead432]⟩
  rw [←actualOldSignedPhysicalBoundarySet432 cut h p] at hq
  obtain ⟨e,he,hee⟩:=Finset.mem_image.mp hq
  refine ⟨e,?_,?_⟩
  · rwa [actualRegularRegisteredFaceBoundaryJan02]
  · exact congrArg Prod.fst hee

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(tc rsel:ℝ)
variable (a:Row)
local notation "P"=>actualOldAffineOffsetRead432 (step:=step)(cutF:=cutF) cutC R tc rsel a
local notation "W"=>actualOldOrdinarySignedNativeField432 M cutC V a.1

/-- Final held predicate is on actual physical coarse stored links,
after the original signed lower-corner/axis map. -/
theorem actualRegularOffsetFaceGoodJan02
    (p:C)
    (hp:actualOldRegisteredFaceReads432 p⊆
      (actualOldPullRead432 step R tc rsel a.2).coarse)
    (hGood:∀q:C,(∃e∈P.held,e.1=q.1)→
      chord (actualOldRegisteredFaceGroup432 V q)≤tc):
    chord (actualOldRegisteredFaceGroup432 W p)≤tc:=by
  obtain ⟨e,he,hle⟩:=actualRegularSignedFaceLowerReadJan02 cutC a.1 p
  have hphys:actualOldOrdinarySignedNativeStored432 cutC a.1 e∈P.held:=by
    unfold actualOldAffineOffsetRead432
    apply Finset.mem_image.mpr
    exact ⟨e,by simp [actualOldReadUnion432,hp he],rfl⟩
  unfold actualOldRegisteredFaceGroup432
  rw [actualOldNativeRegisteredGroupChordSigned432]
  exact hGood (actualOldSignedNativeFace432 cutC a.1 p)
    ⟨_,hphys,hle⟩

/-- Literal true coarse carry used by every actual selected affine
row, with outside non-tested compact comparisons automatic. -/
theorem actualRegularOffsetCandidateGoodJan02
    (ht:0<tc)(hr:0<rsel)
    (hGood:∀q:C,(∃e∈P.held,e.1=q.1)→
      chord (actualOldRegisteredFaceGroup432 V q)≤tc)
    (q:CC C)(hq:q∈actualOldNativeGoodCarryCandidates432 step R a.2):
    chord (actualOldRegisteredFaceGroup432 W q.1)≤tc ∧
    retained tc rsel registeredFaceDistance
      (fun p:C=>chord (actualOldRegisteredFaceGroup432 W p)) q.1=true:=by
  classical
  refine ⟨actualRegularOffsetFaceGoodJan02 cutC R tc rsel a q.1
    (actualRegularCarryCandidateFaceReadsJan02 step R tc rsel a.2 q hq) hGood,?_⟩
  rw [retained_iff]
  intro p
  by_cases hp:tc*Real.exp (registeredFaceDistance q.1 p/rsel)<2
  · have hread:actualOldRegisteredFaceReads432 p⊆
        actualOldSelectorTestReads432 tc rsel q.1:=by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨p,by simp [actualOldSelectorPotentialFaces432,hp],he⟩
    have hch:=actualRegularOffsetFaceGoodJan02 cutC R tc rsel a p
      (hread.trans (actualRegularCarryCandidateRelaxedReadsJan02 step R tc rsel a.2 q hq)) hGood
    have hd:0≤registeredFaceDistance q.1 p:=by unfold registeredFaceDistance;positivity
    exact hch.trans (le_mul_of_one_le_right ht.le (Real.one_le_exp (div_nonneg hd hr.le)))
  · exact (actualCompactChordBound _).trans (le_of_not_gt hp)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRegularCarryCandidateComponentJan02
#print axioms Step17Source.Occupied.Marked.actualRegularCarryCandidateFaceReadsJan02
#print axioms Step17Source.Occupied.Marked.actualRegularCarryCandidateRelaxedReadsJan02
#print axioms Step17Source.Occupied.Marked.actualRegularRegisteredFaceBoundaryJan02
#print axioms Step17Source.Occupied.Marked.actualRegularSignedFaceLowerReadJan02
#print axioms Step17Source.Occupied.Marked.actualRegularOffsetFaceGoodJan02
#print axioms Step17Source.Occupied.Marked.actualRegularOffsetCandidateGoodJan02
