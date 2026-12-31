import ActualOldSignedFlagWitnessCover432
import OriginalActualInnerUnionMagnitude851

/-! True chosen seed inventory on one actual inner owner. Negative
axes change the positive stored read key, not the physical chosen
label. Each original fine/noise seed injects into the signed threshold
roster; each original output Bad site is counted once (not a face).
The literal H2 oriented-start incidence is paid before counting.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualNativeOwnerSeedCount851 XuGap.ActualLocalOwnerRawSeed851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualOwnerEnergyBinding851
  XuGap.NativeSchwartz
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "Y" => NativeSite M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (X0 Xh:I)(L:ℕ)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Y)
local notation "sites" => generatedSeedSites X0 L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(hr:0≤r)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
local notation "Af" => rawOwned (actualInnerMask sites r A) (fun p:F=>actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)
local notation "Ab" => rawOwned (actualInnerMask sites r A) (fun b:B=>actualOldSignedCoarseAnchor432 cutC h b.1)

/-- True physical chosen seed transported into the signed coordinate
labels; flags remain the original physical sites. -/
def actualOldSignedInnerSeedKey432 (s:actualChosenSeeds Sf Sn Bad):F⊕(B⊕Y):=
  Sum.map (actualOldSignedNativeFaceEquiv432 cutF h).symm
    (Sum.map (actualOldSignedNativeStoredEquiv432 cutC h).symm id) s.val

theorem actualOldSignedInnerSeedKeyInjective432:
    Function.Injective (actualOldSignedInnerSeedKey432 Sf Sn Bad cutF cutC h):=by
  intro s t heq
  apply Subtype.ext
  let E:Equiv (F⊕(B⊕Y)) (F⊕(B⊕Y)) :=
    Equiv.sumCongr (actualOldSignedNativeFaceEquiv432 cutF h).symm
      (Equiv.sumCongr (actualOldSignedNativeStoredEquiv432 cutC h).symm (Equiv.refl Y))
  exact E.injective heq

theorem actualOldSignedInnerChosenCount432
    (δ W:ℝ)(hδ:0<δ)(hW:0<W)(ht:0<Xh.t)
    (hFine:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
    (hBond:∀q,X0.bond q=q)
    (χ:ℝ→ℝ)(hχ:∀u,0≤u→u≤1→χ u=1)
    (hProfileF:∀s∈actualInnerSeeds sites r A,∀p:F,s.val=.inl p→
      largeProfile χ (δ*Xh.t) (chord (Xh.fineGroup ((actualOldSignedNativeFaceEquiv432 cutF h).symm p)))≠0)
    (hProfileB:∀s∈actualInnerSeeds sites r A,∀b:B,s.val=.inr (.inl b)→
      largeProfile χ (W*Xh.t) (chord (Xh.noiseGroup ((actualOldSignedNativeStoredEquiv432 cutC h).symm b)))≠0):
    (actualInnerSeeds sites r A).card≤actualN Xh Af Ab (actualOldInnerFlagSites432 X0 L Sf Sn Bad r A) δ W:=by
  classical
  let G:=actualOldInnerFlagSites432 X0 L Sf Sn Bad r A
  let T:=actualChosenSeeds (weakFineSet Xh Af δ ∪ (S Xh∩Af)) (noiseSeedSet Xh Ab W) G
  let key:=actualOldSignedInnerSeedKey432 Sf Sn Bad cutF cutC h
  have hsub:(actualInnerSeeds sites r A).image key⊆T:=by
    intro k hk
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hk
    have ha:actualInnerOwner sites r s=A:=(Finset.mem_filter.mp hs).2
    have hmask:∀y∈sites s,actualInnerMask sites r A y=true:=by
      intro y hy
      exact (actualInnerMaskMem sites r A y).mpr ⟨s,ha,y,hy,by rw [dist_self]; positivity⟩
    cases he:s.val with
    | inl p =>
      let q: F:=(actualOldSignedNativeFaceEquiv432 cutF h).symm p
      have hq:actualOldSignedNativeFace432 cutF h q=p:=(actualOldSignedNativeFaceEquiv432 cutF h).apply_symm_apply p
      have hi:actualOldSignedFineAnchor432 (M:=M) L cutF h q.1∈sites s:=by
        rw [show sites s=physicalFineIncident X0 L p by simp [generatedSeedSites,he]]
        simpa [hq] using actualOldSignedFineOrientedIncident432 X0 cutF h hFine L q
      have ho:q∈Af:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmask _ hi⟩
      have hlow:=actualLargeProfileLower χ (δ*Xh.t) (chord (Xh.fineGroup q))
        (mul_pos hδ ht) (Real.sqrt_nonneg _) hχ (hProfileF s hs p he)
      have hqmem:q∈weakFineSet Xh Af δ ∪ (S Xh∩Af):=by
        by_cases hw:chord (Xh.fineGroup q)≤Xh.t
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho,hlow,hw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hw⟩,ho⟩)
      simpa [T,key,actualOldSignedInnerSeedKey432,he,actualChosenSeeds,q] using hqmem
    | inr u =>
      cases u with
      | inl b =>
        let q:B:=(actualOldSignedNativeStoredEquiv432 cutC h).symm b
        have hq:actualOldOrdinarySignedNativeStored432 cutC h q=b:=(actualOldSignedNativeStoredEquiv432 cutC h).apply_symm_apply b
        have hi:actualOldSignedCoarseAnchor432 cutC h q.1∈sites s:=by
          rw [show sites s=physicalNoiseIncident X0 b by simp [generatedSeedSites,he]]
          simpa [hq] using actualOldSignedNoiseOrientedIncident432 X0 cutC h hBond q
        have ho:q∈Ab:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmask _ hi⟩
        have hlow:=actualLargeProfileLower χ (W*Xh.t) (chord (Xh.noiseGroup q))
          (mul_pos hW ht) (Real.sqrt_nonneg _) hχ (hProfileB s hs b he)
        have hqmem:q∈noiseSeedSet Xh Ab W:=Finset.mem_filter.mpr ⟨ho,hlow⟩
        simpa [T,key,actualOldSignedInnerSeedKey432,he,actualChosenSeeds,q] using hqmem
      | inr y =>
        have hbad:y∈Bad:=by have hh:=s.property; simpa [actualChosenSeeds,he] using hh
        have hi:y∈sites s:=by simp [generatedSeedSites,he]
        have hg:y∈G:=Finset.mem_filter.mpr ⟨hbad,hmask _ hi⟩
        simpa [T,key,actualOldSignedInnerSeedKey432,he,actualChosenSeeds] using hg
  calc
    (actualInnerSeeds sites r A).card=( (actualInnerSeeds sites r A).image key).card:=
      (Finset.card_image_of_injective _ (actualOldSignedInnerSeedKeyInjective432 Sf Sn Bad cutF cutC h)).symm
    _≤T.card:=Finset.card_le_card hsub
    _≤actualN Xh Af Ab G δ W:=by
      rw [T,actualChosenSeedCard,actualN]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _

end
end Step17Source.Occupied.Marked
