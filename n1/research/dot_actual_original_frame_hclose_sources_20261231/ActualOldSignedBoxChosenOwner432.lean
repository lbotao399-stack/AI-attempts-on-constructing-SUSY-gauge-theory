import ActualOldSignedBoxPhysicalIncident432
import ActualOldReverseLocalOwnerLivePrerequisites432

/-! Actual original chosen physical sectors, not inferred threshold sets.
A true strong signed Box source has original physical fine/noise key,
whose oriented anchor is in the genuine profile's incident set. Under
nonzero selected B it must be chosen and joins the same inner owner.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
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
variable (X0:I)(L:ℕ)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)
variable (hr:0≤r)(hAC:A∈actualInnerOwnersOfFull sites r C0)
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "queries" => generatedProfileRows sites r C0
  actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 L covered active)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(bad:Site N.val→Bool)(rlink:Link N.val→ℝ)
variable (hLive:∀l∈queries,actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered bad active rlink l≠0)
variable (ht:0<X0.t)(hδ:0<δ)(hδt:2*δ≤1)(hW:0<W)(hχ:∀u,4≤u→χ u=0)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
variable (hFine:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
variable (hBond:∀q,X0.bond q=q)

theorem actualOldSignedStrongFineBoxOwn432(x:NativeSite M.val)
    (hx:actualInnerMask sites r A x=true)(p:F)
    (hd:dist x (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤18*r)
    (hStrong:X0.t<chord (X0.fineGroup (actualOldSignedNativeFace432 cutF h p))):
    actualInnerMask sites r A (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)=true:=by
  classical
  let f:=actualOldSignedNativeFace432 cutF h p
  let y:=actualOldSignedFineAnchor432 (M:=M) L cutF h p.1
  have hi:y∈physicalFineIncident X0 L f:=actualOldSignedFineOrientedIncident432 X0 cutF h hFine L p
  let l:Pr:=.inl f
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 sites r A hr C0 hAC x y hx
      actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 L covered active) l
    · exact hi
    · simp [l,actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius]
      rw [dist_comm]
      linarith
  have hSf:f∈Sf:=by
    by_contra hf
    have hzero:=actualStrongMandatory χ δ X0.t (chord (X0.fineGroup f)) hδ ht hδt hχ hStrong
    exact hLive l hquery (by simp [l,actualOldOwnerProfileValue432,hf,hzero])
  let s:actualChosenSeeds Sf Sn Bad:=⟨.inl f,by simp [actualChosenSeeds,hSf]⟩
  exact actualOldChosenAnchorInnerMask432 sites r A hr x y s hx hi hd

theorem actualOldSignedStrongNoiseBoxOwn432(x:NativeSite M.val)
    (hx:actualInnerMask sites r A x=true)(b:B)
    (hd:dist x (actualOldSignedCoarseAnchor432 cutC h b.1)≤18*r)
    (hStrong:2*W*X0.t<chord (X0.noiseGroup (actualOldOrdinarySignedNativeStored432 cutC h b))):
    actualInnerMask sites r A (actualOldSignedCoarseAnchor432 cutC h b.1)=true:=by
  classical
  let e:=actualOldOrdinarySignedNativeStored432 cutC h b
  let y:=actualOldSignedCoarseAnchor432 cutC h b.1
  have hi:y∈physicalNoiseIncident X0 e:=actualOldSignedNoiseOrientedIncident432 X0 cutC h hBond b
  let l:Pr:=.inr (.inl e)
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 sites r A hr C0 hAC x y hx
      actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 L covered active) l
    · exact hi
    · simp [l,actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius]
      rw [dist_comm]
      linarith
  have hSn:e∈Sn:=by
    by_contra he
    have hn:smallProfile χ (W*X0.t) (chord (X0.noiseGroup e))≠0:=by
      intro hz
      exact hLive l hquery (by simp [l,actualOldOwnerProfileValue432,he,hz])
    have hsmall:=actualSmallProfileUpper χ (W*X0.t) _ (mul_pos hW ht) hχ hn
    linarith
  let s:actualChosenSeeds Sf Sn Bad:=⟨.inr (.inl e),by simp [actualChosenSeeds,hSn]⟩
  exact actualOldChosenAnchorInnerMask432 sites r A hr x y s hx hi hd

end
end Step17Source.Occupied.Marked
