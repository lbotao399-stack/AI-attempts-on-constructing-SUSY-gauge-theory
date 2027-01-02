import Step05ActualFirstHeldMandatoryPhysicalPrValues432
import Step05ActualFirstRawDefaultOptionalScalarReentry432

/-! Literal same source V0 default and H1 substitutions. First actual held V0 binds the literal original Pr roster and
raw Q/H1, plus actual fixed copied determinant. The sole remaining
chart alignment is actual original A rows/windows, copied D input
and exact signed physical selectors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedOwnerModulus851
variable {N M:ℕ+}{I P KL Seed:Type}[Fintype I][DecidableEq I][Fintype Seed]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
local notation "R" => AffineSlot F B ActualFirstSignedChannel432
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L J:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=P))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)


variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)
    (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)
      (H:=ActualFirstSignedChannel432)(Z:=A.used→ℝ))
    (sg:ℂ)(regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
    (selectedK:Finset KL)(originalSupport:KL→Finset (NativeSite (N*2).val))
    (χ:ℝ→ℝ)(δ W0:ℝ)
    (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)
local notation "V0"=>actualFirstHeldMandatoryPhysicalPrValues432 A L J cutN cutOut T hL hNM
  axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad D sg
  regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension
local notation "Raw"=>actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM
  axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad

/-- Literal V0 likelihood is the raw tagged H1 callback on SAME
physical raw array. It is not a density evaluated at Ubar. -/
theorem firstActualV0RawLikelihood432(z:A.used→ℝ)(l:ActualReferenceTag M):
    V0.likelihood z l=actualFirstRawTaggedLikelihood432 N M L J cutN T hL hNM
      axialDecode member decode δF δQ Cn (A.rawFine z) a b l:=rfl

theorem firstActualV0RawFineDefault432(z:A.used→ℝ)(f:F)(hf:f∉Sf):
    V0.profile z (.inl f)=
      (smallProfile χ (δ*(Raw z actualFirstIdentityChannel432).t)
        (chord ((Raw z actualFirstIdentityChannel432).fineGroup f)):ℂ):=by
  simp [actualFirstHeldMandatoryPhysicalPrValues432,actualFirstHeldMandatoryValues432,
    actualFirstHeldUsedOriginalPr432,actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
    actualFirstRawDefaultValue432,actualFirstHeldFullRawTaggedInput_used432,hf]

theorem firstActualV0RawNoiseDefault432(z:A.used→ℝ)(b:B)(hb:b∉Sn):
    V0.profile z (.inr (.inl b))=
      (smallProfile χ (W0*(Raw z actualFirstIdentityChannel432).t)
        (chord ((Raw z actualFirstIdentityChannel432).noiseGroup b)):ℂ):=by
  simp [actualFirstHeldMandatoryPhysicalPrValues432,actualFirstHeldMandatoryValues432,
    actualFirstHeldUsedOriginalPr432,actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
    actualFirstRawDefaultValue432,actualFirstHeldFullRawTaggedInput_used432,hb]

theorem firstActualV0RawFineFlag432(z:A.used→ℝ)(f:F)(hf:f∈Sf):
    V0.profile z (.inl f)=
      (largeProfile χ (δ*(Raw z actualFirstIdentityChannel432).t)
        (chord ((Raw z actualFirstIdentityChannel432).fineGroup f)):ℂ):=by
  simp [actualFirstHeldMandatoryPhysicalPrValues432,actualFirstHeldMandatoryValues432,
    actualFirstHeldUsedOriginalPr432,actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
    actualFirstRawDefaultValue432,actualFirstHeldFullRawTaggedInput_used432,largeProfile,hf]

theorem firstActualV0RawNoiseFlag432(z:A.used→ℝ)(b:B)(hb:b∈Sn):
    V0.profile z (.inr (.inl b))=
      (largeProfile χ (W0*(Raw z actualFirstIdentityChannel432).t)
        (chord ((Raw z actualFirstIdentityChannel432).noiseGroup b)):ℂ):=by
  simp [actualFirstHeldMandatoryPhysicalPrValues432,actualFirstHeldMandatoryValues432,
    actualFirstHeldUsedOriginalPr432,actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
    actualFirstRawDefaultValue432,actualFirstHeldFullRawTaggedInput_used432,largeProfile,hb]

/-- Local live substitution, on the exact original seed geometry
and local required H1 set: no claim that all global tags are live. -/
theorem firstActualV0LiveH1Raw432(z:A.used→ℝ)
    {sites:Seed→Finset(NativeSite M.val)}{r:ℝ}(o:originalFullSeedComponent851 sites r)
    (hLive:∀l∈generatedLikelihoodRows sites r o (actualFirstTagAnchors432 M),V0.likelihood z l≠0):
    ∀l∈generatedLikelihoodRows sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M L J cutN T hL hNM axialDecode member decode δF δQ Cn
        (A.rawFine z) a b l≠0:=by
  intro l hl
  exact hLive l hl

end Step17Source.Occupied.Marked
