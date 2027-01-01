import ActualOldCenteredSineZeroExtension432

/-! Literal actual old local noise row. Same raw tagged Q(U), same
T identity flat rooted sample, actual held W. First sine strike
and chord Q use the one true local weak patch. Rooted Q is NOT
replaced by a centered field here. The separate corrected linear
transfer later kills its exact coarse gradient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable (cutC:Paper.Lattice M)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(W:Config M.val)(Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))
local notation "Af" => actualOldCenteredFineSine432 step.L cutF U Fweak
local notation "Bc" => actualOldCenteredCoarseSine432 cutC W Cweak
local notation "data" => actualOldCenteredSharedStationaryData432 T cutC

theorem actualOldLocalRawRootedSineReadEq432(e:Link M.val)(c:Fin 3)
    (hinj:Function.Injective P.lift)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (hPair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      (G.site y i) (G.pairPath y i j o),f∈Fweak)
    (hLine:∀j:TagB,∀f∈actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate step.L (.inl e.2)),f∈Fweak):
    actualOldRawRootedBondSineResponse432 G U e c=
      actualOrdinaryStationaryQ1 step data cutF Af
        ((actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1),e.2),c):=by
  rw [actualOldRawRootedSineRecordLinear432 T axialDecode member decode δF δQ Cn U e c hMember,
    actualOldCenteredStationaryRecordQ1Eq432 T cutC hinj Af e c]
  let D:=T.bond actualFirstIdentityChannel432 e
  apply actualOldRootedRecordCompleteLinearReadEq432 step D
  · intro i j o f hf
    have hm:f∈Fweak:=hPair e.1 (by simp) i j o (by
      simpa [D,ActualOldOrdinarySharedReferenceTable432.bond,actualFirstSharedSiteBondRecord432,
        actualOrderedFrameTable,G,actualOldRawSharedLiftPredictorGeometry432] using hf)
    simp [actualOldCenteredFineSineNativeRead432,actualOldSineZeroNative432,hm]
  · intro i j o f hf
    have hm:f∈Fweak:=hPair (advance e.1 e.2) (by simp) i j o (by
      simpa [D,ActualOldOrdinarySharedReferenceTable432.bond,actualFirstSharedSiteBondRecord432,
        actualOrderedFrameTable,G,actualOldRawSharedLiftPredictorGeometry432] using hf)
    simp [actualOldCenteredFineSineNativeRead432,actualOldSineZeroNative432,hm]
  · intro d f hf
    have hm:f∈Fweak:=hLine (decode e d) f (by
      simpa [D,ActualOldOrdinarySharedReferenceTable432.bond,actualFirstSharedSiteBondRecord432,
        actualOrderedFrameTable,G,actualOldRawSharedLiftPredictorGeometry432,hMember] using hf)
    simp [actualOldCenteredFineSineNativeRead432,actualOldSineZeroNative432,hm]

theorem actualOldCenteredSineActualNoiseLocal432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)
    (K:ℕ)(δ:ℝ)(hδ:0≤δ)(hsmall:25*(K:ℝ)*δ<1)
    (hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hL:step.L≤K)
    (rev:FrameOrder≃FrameOrder)
    (hrevExact:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
      rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,rawPair432 G U y i i o=1)
    (hPLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,(G.pairPath y i j o).length≤K)
    (hRLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,(G.rootPath y i o).length≤K)
    (hFweak:∀f∈Fweak,chord (U f)≤δ)(hCweak:∀f∈Cweak,chord (W f)≤δ)
    (hPair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      (G.site y i) (G.pairPath y i j o),f∈Fweak)
    (hRoot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      (G.site y (G.root y)) (G.rootPath y i o),f∈Fweak)
    (hLine:∀j:TagB,∀f∈actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate step.L (.inl e.2)),f∈Fweak)
    (he:e∈Cweak)(hinj:Function.Injective P.lift)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d):
    |curvature (W e*(rawPredictor432 G U a b hδQ e)⁻¹) c-
      actualOrdinaryStationaryNoise1 step data cutF Af Bc
        ((actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1),e.2),c)|≤
      (875*(K:ℝ)^2+38*K)*δ^2:=by
  let Q:=rawPredictor432 G U a b hδQ e
  have hjet:=actualOldRawBondPhysicalSineJetAndChord432 G U a b hδQ e rev K δ hδ hsmall
    hpassF hpassQ hL hrevExact hself hPLen hRLen
    (fun y hy i j o f hf=>hFweak f (hPair y hy i j o f hf))
    (fun y hy i o f hf=>hFweak f (hRoot y hy i o f hf))
    (fun j f hf=>hFweak f (hLine j f hf)) c
  have hQr:=actualOldLocalRawRootedSineReadEq432 T cutC axialDecode member decode δF δQ Cn
    U Fweak e c hinj hMember hPair hLine
  have h1:=actualOldSineProductQuadratic432 (W e) Q⁻¹ c
  rw [actualOldSineInverse432,chordInv] at h1
  have h2:|curvature (W e*Q⁻¹) c-curvature (W e) c+curvature Q c|≤38*(K:ℝ)*δ^2:=
    (by simpa [sub_neg_eq_add] using h1.trans (show chord (W e)*chord Q≤38*(K:ℝ)*δ^2 from by
      nlinarith [mul_le_mul (hCweak e he) hjet.2 (Real.sqrt_nonneg _) hδ]))
  unfold actualOrdinaryStationaryNoise1
  simp only [Pi.sub_apply]
  rw [actualOldCenteredCoarseSineNativeRead432,actualOldSineZeroNative432,if_pos he,←hQr]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h2).1,(abs_le.mp h2).2,
    (abs_le.mp hjet.1).1,(abs_le.mp hjet.1).2]

end
end Step17Source.Occupied.Marked
