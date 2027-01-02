import ActualMandatoryFineFlagRawRadiusJan02
import ActualFreshLiteralRawPredictorRadiusJan02
import B7ActualOldCurrentGaugeCorePhysicalReads432
import ActualIntrinsicMandatoryBroadHardJan02
import OriginalActualRepairMarkComponents851

/-! Exact actual original H300 compulsory fine/noise/q
profile argument coverage by its same owner's H304 broad
chart. Numerical raw tests are distinct from all later
window/repair metadata. The literal fresh T0 fixed-stage
radius is paid before delay. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 NativeSchwartz
noncomputable section
variable {N M:ℕ+}{TagA TagB Seed:Type}
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (cutF:Paper.Lattice N)(V:Config M.val)(order:Site M.val→FrameOrder)
variable (hs:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "T"=>actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF V order hs
local notation "P0"=>actualOldNativeT0Radius432 step.L step.J
local notation "Box"=>(Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)(member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Box)→TagB)(δF δQ Cn:ℝ)
local notation "G"=>actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
variable (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (r:ℝ)(hr:1≤r)
variable (hDelay:((12*P0+step.L+3:ℕ):ℝ)≤4*r)
variable (sites:Seed→Finset (NativeSite M.val))(covered:Site N.val→Bool)(active:Link N.val→Bool)
local notation "anchors"=>actualOldOwnerProfileAnchors432 X step.L covered active
local notation "Raw"=>actualOldCurrentDefaultRawReads432 G X

/-- Both coarse endpoints of the literal physical stored
bond are within one native unit. -/
private theorem actualProfileBondEndpointMetricJan02(e:Link M.val)
    (x y:Site M.val)(hx:x=e.1∨x=advance e.1 e.2)
    (hy:y=e.1∨y=advance e.1 e.2):
    dist (toNativeSite x) (toNativeSite y)≤1:=by
  have h:dist (toNativeSite e.1) (toNativeSite (advance e.1 e.2))≤1:=by
    change (nativeSupDist (toNativeSite e.1) (toNativeSite (advance e.1 e.2)):ℝ)≤1
    exact_mod_cast ActualRepairMarkComponents851.storedStepDist e.1 e.2
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · simp
  · exact h
  · rw [dist_comm];exact h
  · simp

/-- For every real compulsory fine/noise/q numerical raw
argument, its base parent is within 4r of ANY actual profile
anchor. The other two original profile cases use no hard raw
inputs, which is exactly the actual original dispatcher. -/
theorem actualMandatoryProfileRawAnchorRadiusJan02(p:Pr)(x:NativeSite M.val)
    (hx:x∈anchors p)(e:Link N.val)(he:e∈Raw p):
    dist x (nativeCenteredParent (m:=M.val) step.L e.1)≤4*r:=by
  classical
  rcases p with f|⟨b|⟨q|⟨l|l⟩⟩⟩
  · change x∈physicalFineIncident X step.L f at hx
    have h0:∃u:Site N.val,u∈({X.fx f,advance (X.fx f) (X.fμ f),
        advance (X.fx f) (X.fν f),advance (advance (X.fx f) (X.fμ f)) (X.fν f)}:Finset _)
      ∧nativeCenteredParent step.L u=x:=by
      simp only [physicalFineIncident,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h|h|h
      · exact ⟨_,by simp,h.symm⟩
      · exact ⟨_,by simp,h.symm⟩
      · exact ⟨_,by simp,h.symm⟩
      · exact ⟨_,by simp,h.symm⟩
    obtain ⟨u,hu,rfl⟩:=h0
    have ht:=actualFineFaceRawToCornerParentRadiusJan02 step.L hNM (X.fx f) u
      (X.fμ f) (X.fν f) e hu he
    exact ht.trans (by linarith)
  · change x∈physicalNoiseIncident X b at hx
    obtain ⟨y,hy,ht⟩:=actualFreshLiteralRawBondRadiusJan02 cutF V order hs
      axialDecode member decode δF δQ Cn (X.bond b) e he
    simp only [physicalNoiseIncident,Finset.mem_insert,Finset.mem_singleton] at hx
    have hx':∃u:Site M.val,(u=(X.bond b).1∨u=advance (X.bond b).1 (X.bond b).2)∧
      toNativeSite u=x:=by
      rcases hx with h|h
      · exact ⟨_,Or.inl rfl,h.symm⟩
      · exact ⟨_,Or.inr rfl,h.symm⟩
    obtain ⟨u,hu,rfl⟩:=hx'
    have hb:=actualProfileBondEndpointMetricJan02 (X.bond b) u y hu hy
    exact (dist_triangle _ (toNativeSite y) _).trans (by push_cast at ht hDelay;linarith)
  · change x∈(if covered q then ∅ else {nativeCenteredParent (m:=M.val) step.L q}) at hx
    split at hx
    · simp at hx
    · have hx':x=nativeCenteredParent (m:=M.val) step.L q:=Finset.mem_singleton.mp hx
      rw [hx']
      exact (actualIncomingFlagRawParentRadiusJan02 step.L hNM q e he).trans (by linarith)
  · simp [actualOldCurrentDefaultRawReads432] at he
  · simp [actualOldCurrentDefaultRawReads432] at he

/-- Actual mandatory profile membership at original H300
pays the same owner's original H304 broad protector, using
literal complete numerical raw reads and no second owner. -/
theorem actualMandatoryProfileHardBroadJan02
    (o:originalFullSeedComponent851 sites r)(p:Pr)
    (hp:p∈originalFullMandatoryQueries851 sites r actualOldOwnerProfileKind432 anchors o)
    (e:Link N.val)(he:e∈Raw p)(ha:active e=true):
    actualIntrinsicBroadProfileKeyJan02 (F:=F)(B:=B) e∈
      originalFullMandatoryQueries851 sites r actualOldOwnerProfileKind432 anchors o:=by
  classical
  obtain ⟨s,hseed,x,hx,y,hy,hnear⟩:=
    (originalFullMandatoryQueryMem851 sites r actualOldOwnerProfileKind432 anchors o p).mp hp
  have hrad:=actualMandatoryProfileRawAnchorRadiusJan02 cutF V order hs
    axialDecode member decode δF δQ Cn X r hr hDelay covered active p x hx e he
  have h300:dist x y≤300*r:=by
    rcases p with f|⟨b|⟨q|⟨l|l⟩⟩⟩
    · simpa [actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius] using hnear
    · simpa [actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius] using hnear
    · simpa [actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius] using hnear
    · simp [actualOldCurrentDefaultRawReads432] at he
    · simp [actualOldCurrentDefaultRawReads432] at he
  exact actualIntrinsicMandatoryBroadNearJan02 X step.L r covered active sites o e ha s hseed y hy
    ((dist_triangle (nativeCenteredParent (m:=M.val) step.L e.1) x y).trans (by
      rw [dist_comm (nativeCenteredParent (m:=M.val) step.L e.1) x];linarith))

/-- Literal original H1 likelihood's complete moving raw U
read within4r of any of its actual site/bond anchors. The
same full tag tuple is held; no extra tag sample. -/
theorem actualMandatoryLikelihoodRawAnchorRadiusJan02
    (k:ActualOldReverseLikelihoodKey432 M.val)
    (x:NativeSite M.val)(hx:x∈actualOldReverseLikelihoodAnchors432 k)
    (e:Link N.val)(he:e∈rawLikelihoodCompleteReads432 G k):
    dist x (nativeCenteredParent (m:=M.val) step.L e.1)≤4*r:=by
  classical
  rcases k with ⟨u,k⟩
  cases k with
  | none=>
    have h0:x=u:=by simpa [actualOldReverseLikelihoodAnchors432] using hx
    subst x
    have ht:=actualFreshLiteralRawFrameRadiusJan02 cutF V order hs
      axialDecode member decode δF δQ Cn (actualOldLikelihoodStoredSite432 u) e he
    rw [actualOldLikelihoodStoredSite_toNative432] at ht
    exact ht.trans (by push_cast at ht hDelay ⊢;linarith)
  | some μ=>
    let b:Link M.val:=(actualOldLikelihoodStoredSite432 u,μ)
    obtain ⟨y,hy,ht⟩:=actualFreshLiteralRawBondRadiusJan02 cutF V order hs
      axialDecode member decode δF δQ Cn b e he
    have hx':x=toNativeSite b.1∨x=toNativeSite (advance b.1 b.2):=by
      simpa [actualOldReverseLikelihoodAnchors432,b,actualOldLikelihoodStoredSite_toNative432] using hx
    obtain ⟨u',hu',rfl⟩:∃u':Site M.val,
      (u'=b.1∨u'=advance b.1 b.2)∧toNativeSite u'=x:=by
      rcases hx' with h|h
      · exact ⟨_,Or.inl rfl,h.symm⟩
      · exact ⟨_,Or.inr rfl,h.symm⟩
    have hb:=actualProfileBondEndpointMetricJan02 b u' y hu' hy
    exact (dist_triangle _ (toNativeSite y) _).trans (by push_cast at ht hDelay;linarith)

theorem actualMandatoryLikelihoodHardBroadJan02
    (o:originalFullSeedComponent851 sites r)(k:ActualOldReverseLikelihoodKey432 M.val)
    (hk:k∈originalFullMandatoryQueries851 sites r
      (fun _=>OriginalShortMandatoryKind851.likelihood) actualOldReverseLikelihoodAnchors432 o)
    (e:Link N.val)(he:e∈rawLikelihoodCompleteReads432 G k)(ha:active e=true):
    actualIntrinsicBroadProfileKeyJan02 (F:=F)(B:=B) e∈
      originalFullMandatoryQueries851 sites r actualOldOwnerProfileKind432 anchors o:=by
  classical
  obtain ⟨s,hseed,x,hx,y,hy,hnear⟩:=
    (originalFullMandatoryQueryMem851 sites r
      (fun _=>OriginalShortMandatoryKind851.likelihood) actualOldReverseLikelihoodAnchors432 o k).mp hk
  have hrad:=actualMandatoryLikelihoodRawAnchorRadiusJan02 cutF V order hs
    axialDecode member decode δF δQ Cn r hDelay k x hx e he
  have h1:dist x y≤r:=by simpa [OriginalShortMandatoryKind851.radius] using hnear
  exact actualIntrinsicMandatoryBroadNearJan02 X step.L r covered active sites o e ha s hseed y hy
    ((dist_triangle (nativeCenteredParent (m:=M.val) step.L e.1) x y).trans (by
      rw [dist_comm (nativeCenteredParent (m:=M.val) step.L e.1) x]
      linarith))

end
end Step17Source.Occupied.Marked
