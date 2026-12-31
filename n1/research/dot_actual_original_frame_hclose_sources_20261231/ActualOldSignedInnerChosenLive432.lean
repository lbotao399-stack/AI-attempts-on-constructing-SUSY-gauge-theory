import ActualOldSignedInnerChosenCount432

/-! A true chosen seed inside the actual inner owner queries its
OWN physical H300 profile, because its generated incident anchor
lies in both the seed and that exact profile anchor set. The same
selected live product, not an independently assumed threshold,
pays the signed profile lower. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (Xref X0 Xh:I)(L:ℕ)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites Xref L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)
variable (hr:0≤r)(hAC:A∈actualInnerOwnersOfFull sites r C0)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(bad:Site N.val→Bool)(rlink:Link N.val→ℝ)
local notation "queries" => generatedProfileRows sites r C0
  actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 Xref L covered active)
variable (hLive:∀l∈queries,actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn
  covered bad active rlink l≠0)
variable (ht:Xh.t=X0.t)
variable (hFine0:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
variable (hFineh:∀q,Xh.fx q=q.1 ∧ Xh.fμ q=orderedFaceAxis q.2 0 ∧ Xh.fν q=orderedFaceAxis q.2 1)
variable (hBond0:∀b,X0.bond b=b)(hBondh:∀b,Xh.bond b=b)
variable (hU:Xh.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h)
variable (hV:Xh.V=actualOldOrdinarySignedNativeField432 M cutC X0.V h)
variable (hQ:Xh.Q=actualOldOrdinarySignedNativeField432 M cutC X0.Q h)

theorem actualOldSignedInnerFineChosenProfile432(s:actualChosenSeeds Sf Sn Bad)
    (hs:s∈actualInnerSeeds sites r A)(p:F)(hp:s.val=.inl p):
    largeProfile χ (δ*Xh.t) (chord (Xh.fineGroup ((actualOldSignedNativeFaceEquiv432 cutF h).symm p)))≠0:=by
  classical
  let q: F:=(actualOldSignedNativeFaceEquiv432 cutF h).symm p
  have hqp:actualOldSignedNativeFace432 cutF h q=p:=(actualOldSignedNativeFaceEquiv432 cutF h).apply_symm_apply p
  let x:=generatedSeedAnchor Xref L (fun x=>x) Sf Sn Bad s
  have hx:x∈sites s:=actualGeneratedSeedAnchorMem Xref L (fun x=>x) Sf Sn Bad s
  have ho:actualInnerOwner sites r s=A:=(Finset.mem_filter.mp hs).2
  have hm:actualInnerMask sites r A x=true:=(actualInnerMaskMem sites r A x).mpr
    ⟨s,ho,x,hx,by rw [dist_self]; positivity⟩
  have hmem:p∈Sf:=by have hh:=s.property; simpa [actualChosenSeeds,hp] using hh
  let l:ActualOldOwnerProfileKey432 F B N.val:=.inl p
  have hl:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 sites r A hr C0 hAC x x hm
      actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 Xref L covered active) l
    · simpa [l,actualOldOwnerProfileAnchors432,generatedSeedSites,hp] using hx
    · simp [l,actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius]
      positivity
  intro hz
  rw [ht,actualOldRegisteredSignedFineChord432 X0 Xh cutF h hFine0 hFineh hU,hqp] at hz
  exact hLive l hl (by simp [l,actualOldOwnerProfileValue432,hmem,hz])

theorem actualOldSignedInnerNoiseChosenProfile432(s:actualChosenSeeds Sf Sn Bad)
    (hs:s∈actualInnerSeeds sites r A)(b:B)(hb:s.val=.inr (.inl b)):
    largeProfile χ (W*Xh.t) (chord (Xh.noiseGroup ((actualOldSignedNativeStoredEquiv432 cutC h).symm b)))≠0:=by
  classical
  let q:B:=(actualOldSignedNativeStoredEquiv432 cutC h).symm b
  have hqb:actualOldOrdinarySignedNativeStored432 cutC h q=b:=(actualOldSignedNativeStoredEquiv432 cutC h).apply_symm_apply b
  let x:=generatedSeedAnchor Xref L (fun x=>x) Sf Sn Bad s
  have hx:x∈sites s:=actualGeneratedSeedAnchorMem Xref L (fun x=>x) Sf Sn Bad s
  have ho:actualInnerOwner sites r s=A:=(Finset.mem_filter.mp hs).2
  have hm:actualInnerMask sites r A x=true:=(actualInnerMaskMem sites r A x).mpr
    ⟨s,ho,x,hx,by rw [dist_self]; positivity⟩
  have hmem:b∈Sn:=by have hh:=s.property; simpa [actualChosenSeeds,hb] using hh
  let l:ActualOldOwnerProfileKey432 F B N.val:=.inr (.inl b)
  have hl:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 sites r A hr C0 hAC x x hm
      actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 Xref L covered active) l
    · simpa [l,actualOldOwnerProfileAnchors432,generatedSeedSites,hb] using hx
    · simp [l,actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius]
      positivity
  intro hz
  rw [ht,actualOldRegisteredSignedNoiseChord432 X0 Xh cutC h hBond0 hBondh hV hQ,hqb] at hz
  exact hLive l hl (by simp [l,actualOldOwnerProfileValue432,hmem,hz])
end
end Step17Source.Occupied.Marked
