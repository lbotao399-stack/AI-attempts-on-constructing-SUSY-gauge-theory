import Step05ActualFirstSignedTypedSeedCountAssembly432
import Step05ActualSignedAnchoredChosenCountLocalPayload432
import Step05ActualFirstSignedNoiseStrongWitness432

/-! Actual first signed-channel chosen inner seed count. Physical
raw faces inverse signed face equivalence, physical soft bonds
inverse signed stored equivalence, physical Bad identity.
Original profile lower and actual true anchor incidences. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualAnchoredInnerChosenCount851
  XuGap.ActualLocalOwnerRawSeed851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualOwnerEnergyBinding851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432

variable {C K:Type}[Fintype C][Fintype K][DecidableEq C]
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
local notation "idH" => actualFirstIdentityChannel432
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "SITES" => firstGeneratedSeedSites N M L cutFine cutN X idH id Sf Sn Bad

theorem actualFirstSignedTypedSeedCountLocalPayload432
    (center:Paper.Lattice N)(h:H)
    (hFShape:∀h q,(X h).fx q=q.1 ∧ (X h).fμ q=orderedFaceAxis q.2 0 ∧ (X h).fν q=orderedFaceAxis q.2 1)
    (hBShape:∀h b,(X h).bond b=b)
    (hU:(X h).U=actualFirstRawSignedNativeField432 N cutFine center h (X idH).U)
    (hV:(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (hQ:∀b,(X h).Q b=if h.2 b.2 then (X idH).Q
      (actualOldOrdinarySignedNativeStored432 cutOut h b)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b))⁻¹)
    (ht:(X h).t=(X idH).t)(r:ℝ)(hr:0≤r)(A:ActualInnerComponent SITES r)
    (δ W:ℝ)(hδ:0<δ)(hW:0<W)(hT:0<(X idH).t)
    (χ:ℝ→ℝ)(hχ:∀z,0≤z→z≤1→χ z=1)
    (hF:∀q:RF,.inl q∈payload Sf Sn Bad SITES r A→
      largeProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup q))≠0)
    (hB:∀b:RB,.inr (.inl b)∈payload Sf Sn Bad SITES r A→
      largeProfile χ (W*(X idH).t) (chord ((X idH).noiseGroup b))≠0):
    let ef:Equiv.Perm RF:=(actualFirstRawSignedFaceEquiv432 N cutFine center h).symm
    let eb:Equiv.Perm RB:=(actualFirstSignedNoiseNativeEquiv432 M cutOut h).symm
    let Q:=actualPhysicalChannelPayload432 Sf Sn Bad SITES r A ef eb
    (actualInnerSeeds SITES r A).card≤actualN (X h)
      (rawOwned (actualInnerMask SITES r A)
        (actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutFine center h))
      (rawOwned (actualInnerMask SITES r A) (fun b=>actualOldSignedCoarseAnchor432 cutOut h b.1))
      Q.toRight.toRight δ W:=by
  classical
  let ef:Equiv.Perm RF:=(actualFirstRawSignedFaceEquiv432 N cutFine center h).symm
  let eb:Equiv.Perm RB:=(actualFirstSignedNoiseNativeEquiv432 M cutOut h).symm
  have hf:∀q:RF,.inl q∈payload Sf Sn Bad SITES r A→δ*(X h).t≤chord ((X h).fineGroup (ef q)):=by
    intro q hq
    rw [ht,actualFirstRegisteredRawSignedChord432 N M L cutN cutFine X center h hFShape hU,
      show actualFirstRawSignedFaceEquiv432 N cutFine center h (ef q)=q from
        (actualFirstRawSignedFaceEquiv432 N cutFine center h).apply_symm_apply q]
    exact actualLargeProfileLower χ _ _ (mul_pos hδ hT) (Real.sqrt_nonneg _) hχ (hF q hq)
  have hb:∀b:RB,.inr (.inl b)∈payload Sf Sn Bad SITES r A→W*(X h).t≤chord ((X h).noiseGroup (eb b)):=by
    intro b hb
    rw [ht,actualFirstSignedNoiseChord432 N M L cutFine cutN cutOut X h (eb b)
      hBShape hV (hQ _)]
    have he:actualOldOrdinarySignedNativeStored432 cutOut h (eb b)=b:=
      (actualFirstSignedNoiseNativeEquiv432 M cutOut h).apply_symm_apply b
    rw [he]
    exact actualLargeProfileLower χ _ _ (mul_pos hW hT) (Real.sqrt_nonneg _) hχ (hB b hb)
  apply actualSignedAnchoredChosenCountLocalPayload432 (X h) Sf Sn Bad SITES r A ef eb hr
    (actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutFine center h)
    (fun b=>actualOldSignedCoarseAnchor432 cutOut h b.1) id _ δ W hf hb
  intro s
  rcases s with ⟨s,hs⟩
  rcases s with q|(b|x)
  · have hh:=actualFirstRawSignedAnchorIncident432 N M L cutN cutFine center h (ef q)
    have he:actualFirstRawSignedFaceEquiv432 N cutFine center h (ef q)=q:=
      (actualFirstRawSignedFaceEquiv432 N cutFine center h).apply_symm_apply q
    rw [he] at hh
    obtain ⟨hx,hi,hj⟩:=hFShape idH q
    simpa [actualPhysicalChannelPayloadEquiv432,firstGeneratedSeedSites,componentFineFace,
      hx,hi,hj] using hh
  · have hh:=actualFirstSignedNoiseAnchorIncident432 M cutOut h (eb b)
    have he:actualFirstSignedNoiseNativeEquiv432 M cutOut h (eb b)=b:=
      (actualFirstSignedNoiseNativeEquiv432 M cutOut h).apply_symm_apply b
    rw [he] at hh
    simpa [actualPhysicalChannelPayloadEquiv432,firstGeneratedSeedSites,physicalNoiseIncident,hBShape] using hh
  · simp [actualPhysicalChannelPayloadEquiv432,firstGeneratedSeedSites]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedTypedSeedCountLocalPayload432
