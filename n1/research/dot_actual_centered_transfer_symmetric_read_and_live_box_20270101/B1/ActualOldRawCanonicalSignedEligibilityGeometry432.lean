import ActualOldRawCanonicalSignedPatchFaceChord432

/-! Complete actual canonical original raw site eligible
tag predicate under signed field and true lifted patch
edge/face permutations. Exact complete negative queries;
the same original eligible denominator follows. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "Lift"=>(T.sites actualFirstIdentityChannel432).lift
variable (p:ℕ)(hp:0<p)
variable (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j∧
  Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
variable (hLift:Function.Injective Lift)
variable (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:I,Lift i=actualOldFramePatchOffset432 p x)
variable (hOddL:2*(step.L/2)=step.L-1)(hCap:step.J*(step.L/2)≤(p-1)/2)
variable (hOddP:2*(p/2)=p-1)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldRawCanonicalSmoothedGeometry432 T p hp hinside hLift hcomplete hOddL hCap δF δQ Cn
local notation "P"=>actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h
local notation "EA"=>actualOldSignedRawSiteTagPairEquiv432 T p hp hinside hLift hcomplete h
local notation "Ac"=>actualOldSignedNativeOrientedStart432 cutC h
local notation "hP"=>actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h
local notation "PE"=>actualOldSignedRawPatchEdgeEquiv432 Lift P h hP
local notation "PF"=>actualOldSignedRawPatchFaceEquiv432 Lift P h hP hLift
variable (U:Config N.val)
local notation "Uh"=>actualOldOrdinarySignedNativeField432 N cutF U h

/-- Actual internal edge's old endpoint member j lies one
true signed fine step after i. This converts the lifted edge
condition to the real native stored path, not a shortest
periodic route guess. -/
theorem actualOldRawPatchEdgePhysicalEnd432(y:Site M.val)(e:ActualOldRawPatchEdge432 Lift):
    advance (G.site y e.val.1) e.val.2.2=G.site y e.val.2.1:=by
  change endSigned (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift e.val.1)))
    [Sum.inl e.val.2.2]=endSigned _ (canonicalRoute (Lift e.val.2.1))
  rw [←endSigned_append]
  apply actualSameLiftEnd
  intro j
  rw [signedNet_append,canonicalRoute_net,canonicalRoute_net,e.property]
  by_cases hj:j=e.val.2.2 <;> simp [signedNet,actualOldRawPatchUnit432,hj]

theorem actualOldRawCanonicalAxialEdgeChord432(y:Site M.val)(a:I×FrameOrder)
    (e:ActualOldRawPatchEdge432 Lift):
    chord (actualOldRawAxialEdgeResidual432 G Uh y a e)=
      chord (actualOldRawAxialEdgeResidual432 G U (Ac y) (EA a) (PE e)):=by
  let x:=G.site y e.val.1
  let z:=G.site y e.val.2.1
  let μ:=e.val.2.2
  have he:=actualOldRawPatchEdgePhysicalEnd432 T p hp hinside hLift hcomplete hOddL hCap δF δQ Cn y e
  have hAx:=actualOldRawCanonicalSignedAxial432 T p hp hinside hLift hcomplete hOddL hCap hOddP
    cutC h δF δQ Cn U y a
  have hs:=actualOldSignedNativePositiveStored432 cutF h x μ
  have hsite:=actualOldSignedRawSharedMemberSite432 T cutC h P hP y
  have hend:=actualOldSignedNativeStepEnd432 cutF h x (.inl μ)
  rw [show stepEnd x (.inl μ)=z by simpa [x,z,μ,stepEnd] using he] at hend
  by_cases hp:h.2 μ
  · unfold actualOldRawAxialEdgeResidual432
    simp [PE,actualOldSignedRawPatchEdgeEquiv432,actualOldSignedRawPatchEdgeMove432,μ,hp,
      actualOldRawCanonicalSmoothedGeometry432,actualOldRawSharedLiftPredictorGeometry432,
      actualOldNativeSignedStoredValue432,hAx,hs,hsite,x]
  · unfold actualOldRawAxialEdgeResidual432
    simp [PE,actualOldSignedRawPatchEdgeEquiv432,actualOldSignedRawPatchEdgeMove432,μ,hp,
      actualOldRawCanonicalSmoothedGeometry432,actualOldRawSharedLiftPredictorGeometry432,
      actualOldNativeSignedStoredValue432,hAx,hs,hsite,x] at hend ⊢
    rw [←chordInv, mul_inv_rev,mul_inv_rev]
    simp [hend,x,z,μ,stepEnd,actualOldSignedPhysicalStep432,hp,hsite]

theorem actualOldRawCanonicalSiteEligible432(y:Site M.val)(a:I×FrameOrder):
    rawSiteEligible432 G U (Ac y) (EA a)↔rawSiteEligible432 G Uh y a:=by
  exact actualOldRawSiteEligibleMove432 G G Uh U y (Ac y) EA PE PF rfl
    (fun a e=>(actualOldRawCanonicalAxialEdgeChord432 T p hp hinside hLift hcomplete hOddL hCap hOddP
      cutC h δF δQ Cn U y a e).symm)
    (fun f=>(actualOldRawSharedPatchPhysicalChordMove432 T cutC h P hP hLift U y f).symm) a

end
end Step17Source.Occupied.Marked
