import ActualFirstScalarFiniteRegroupCompiler432
import ActualOldNativeOutputBadClearance432
import ActualOldNativeAffineSignedFaceEquiv432
import ActualOldAllChannelCopiedAffineRows432

/-! Exact failed original output selector and true Bad witness.
The raw retained negative test remains in actual original PairRead.
Source candidate; no arbitrary new seed. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualChosenSeedSector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def firstScalarFailedRawFaces (U:Config n)(t rsel:ℝ)(p:RegisteredFace n):Finset (RegisteredFace n):=by
  classical
  exact (actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p).filter fun q=>
    t*Real.exp (registeredFaceDistance p q/rsel)<
      chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))

/-- True failed selector, all violating labels retained. -/
theorem firstScalarFailedRawFaces_nonempty (U:Config n)(t rsel:ℝ)(p:RegisteredFace n)
    (h:actualOldNativeEllKeep432 U t rsel p=false):
    (firstScalarFailedRawFaces U t rsel p).Nonempty:=by
  classical
  by_contra! he
  have heq:actualOldNativeEllKeep432 U t rsel p=true:=by
    apply (actualOldRetainedRelevant_iff432 t rsel registeredFaceDistance
      (fun q=>chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)))
      (fun q=>actualCompactChordBound _) p).mpr
    intro q hq
    by_contra! ht
    exact he q (by simp [firstScalarFailedRawFaces,hq,ht])
  rw [h] at heq
  contradiction

theorem firstScalarFailedRawStrong (U:Config n)(t rsel:ℝ)(ht:0≤t)(hr:0<rsel)
    (p q:RegisteredFace n)(hq:q∈firstScalarFailedRawFaces U t rsel p):
    t<chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)):=by
  classical
  have hq':=(Finset.mem_filter.mp hq).2
  have hdist:0≤registeredFaceDistance p q:=by unfold registeredFaceDistance;positivity
  have hExp:1≤Real.exp (registeredFaceDistance p q/rsel):=
    (Real.exp_zero ▸ Real.exp_le_exp.mpr (div_nonneg hdist hr.le))
  exact (by simpa using mul_le_mul_of_nonneg_left hExp ht).trans_lt hq'

theorem firstScalarFailedRawRead (U:Config n)(t rsel:ℝ)(p q:RegisteredFace n)
    (u v:ActualOldNativeEllColumn432)(hq:q∈firstScalarFailedRawFaces U t rsel p):
    actualOldNativeEllFaceRead432 q⊆actualOldNativeEllPairRead432 t rsel p u v:=by
  intro e he
  have h0:e∈(actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p).biUnion
      actualOldNativeEllFaceRead432:=Finset.mem_biUnion.mpr ⟨q,(Finset.mem_filter.mp hq).1,he⟩
  unfold actualOldNativeEllPairRead432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h0)))

/-- Actual native signed affine chart is exactly the original
paper MID signed chart about cut+1, after undoing that same cut.
This is the geometric bridge for the true bad-face decoder. -/
theorem firstScalarOriginalSignedSiteBridge (M:ℕ+)(cut:Paper.Lattice M)
    (h:ActualOldNativeAffineChannel432)(x:Site M.val):
    siteEquiv M cut (actualOldNativeAffineSignedSite432 h x)=
      actualFirstSignedMidSiteAt432 M h (cut+1) (siteEquiv M cut x):=by
  funext j
  rw [site_apply,finEquiv_cast]
  unfold actualOldNativeAffineSignedSite432
  rw [fromNativeSiteCoord]
  simp only [actualFirstSignedMidSiteAt432,actualFirstSignedSite432,Pi.add_apply,
    Pi.sub_apply,Pi.one_apply]
  rw [site_apply,finEquiv_cast]
  by_cases hs:h.2 (h.1.symm j) <;> simp [hs,toNativeSite] <;> ring

theorem firstScalarOriginalSignedStoredBridge (M:ℕ+)(cut:Paper.Lattice M)
    (h:ActualOldNativeAffineChannel432)(e:Link M.val):
    actualOldOrdinarySignedNativeStored432 cut h e=actualOldNativeAffineSignedStored432 h e:=by
  rcases e with ⟨x,i⟩
  unfold actualOldOrdinarySignedNativeStored432 actualFirstSignedMidStoredAt432
    actualOldNativeAffineSignedStored432
  dsimp only []
  rw [←firstScalarOriginalSignedSiteBridge M cut h x]
  by_cases hi:h.2 i
  · simp [hi]
  · have hr:siteEquiv M cut (retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i))=
        siteEquiv M cut (actualOldNativeAffineSignedSite432 h x)-Paper.unitStep (h.1 i):=by
      have ha:=advance_equal M cut (retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i)) (h.1 i)
      rw [advance_retreat] at ha
      exact eq_sub_of_add_eq ha.symm
    rw [←hr]
    simp [hi]

theorem firstScalarOriginalSignedFieldBridge (M:ℕ+)(cut:Paper.Lattice M)
    (h:ActualOldNativeAffineChannel432)(V:Config M.val):
    actualOldOrdinarySignedNativeField432 M cut V h=actualOldNativeAffineSignedField432 V h:=by
  funext e
  unfold actualOldOrdinarySignedNativeField432 actualOldNativeAffineSignedField432
  let m:=HeldHaar.ownerSourceMulEquiv
  have hm:∀u:SU2,sourceLink (HeldHaar.ownerLink u)=u:=m.right_inv
  rw [←firstScalarOriginalSignedStoredBridge M cut h e]
  by_cases hs:h.2 e.2
  · simp [sourceConfig,actualFirstSignedMidPullFieldAt432,actualNativeFieldToPaper,
      actualOldOrdinarySignedNativeStored432,hs,hm]
  · simp [sourceConfig,actualFirstSignedMidPullFieldAt432,actualNativeFieldToPaper,
      actualOldOrdinarySignedNativeStored432,hs,←m.map_inv,hm]

/-- The literal physical first coarse Bad filter uses only the
external raw output group and tc, not incoming diagonal history,
auxiliary repaired Wstar, or fitted mean. -/
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(V Q:Config M.val)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput actualHardTwoPoleSplit step row v U Ubar V Q cut
local notation "Bad"=>actualOldNativeOutputBadSites432 actualHardTwoPoleSplit step row v U Ubar V Q cut

theorem firstScalarBadPhysicalLowerFace432
    (q:RegisteredFace M.val)
    (hq:v.tc<chord (plaquetteGroup V q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))):
    toNativeSite q.1∈Bad:=by
  classical
  unfold actualOldNativeOutputBadSites432
  exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,by simp [X]⟩

/-- Native signed face producer already proves chord equality
at the true positive lower physical face, including both
negative predecessor directions. The remaining exact Paper/native
chart equality can be supplied by the centered stored bridge. -/
theorem firstScalarFailedPhysicalBad432
    (h:ActualOldNativeAffineChannel432)(p q:RegisteredFace M.val)
    (ht:0≤v.tc)(hr:0<v.rsel)
    (hq:q∈firstScalarFailedRawFaces (actualOldNativeAffineSignedField432 V h) v.tc v.rsel p):
    toNativeSite (actualOldNativeAffineRegisteredFaceEquiv432 h q).1∈Bad:=by
  have hs:=firstScalarFailedRawStrong _ _ _ ht hr p q hq
  rw [actualOldNativeAffineRegisteredFaceChord432 h V q] at hs
  exact firstScalarBadPhysicalLowerFace432 step row v U Ubar V Q cut _ hs

theorem firstScalarFailedOriginalBad432
    (cutC:Paper.Lattice M)(h:ActualOldNativeAffineChannel432)(p q:RegisteredFace M.val)
    (ht:0≤v.tc)(hr:0<v.rsel)
    (hq:q∈firstScalarFailedRawFaces (actualOldOrdinarySignedNativeField432 M cutC V h)
      v.tc v.rsel p):
    toNativeSite (actualOldNativeAffineRegisteredFaceEquiv432 h q).1∈Bad:=by
  rw [firstScalarOriginalSignedFieldBridge] at hq
  exact firstScalarFailedPhysicalBad432 step row v U Ubar V Q cut h p q ht hr hq

def firstScalarFailedPhysicalSites432
    (cutC:Paper.Lattice M)(h:ActualOldNativeAffineChannel432)(p:RegisteredFace M.val):
    Finset (NativeSite M.val):=
  (firstScalarFailedRawFaces (actualOldOrdinarySignedNativeField432 M cutC V h)
    v.tc v.rsel p).biUnion fun q=>
      let f:=actualOldNativeAffineRegisteredFaceEquiv432 h q
      {toNativeSite f.1,toNativeSite (advance f.1 (orderedFaceAxis f.2 0)),
       toNativeSite (advance f.1 (orderedFaceAxis f.2 1)),
       toNativeSite (advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1))}

theorem firstScalarFailedPhysicalSites_bad432
    (cutC:Paper.Lattice M)(h:ActualOldNativeAffineChannel432)(p:RegisteredFace M.val)
    (ht:0≤v.tc)(hr:0<v.rsel):
    firstScalarFailedPhysicalSites432 v V cutC h p⊆Bad :=by
  classical
  intro x hx
  obtain ⟨q,hq,hx⟩:=Finset.mem_biUnion.mp hx
  rw [firstScalarOriginalSignedFieldBridge] at hq
  have hs:=firstScalarFailedRawStrong _ _ _ ht hr p q hq
  rw [actualOldNativeAffineRegisteredFaceChord432 h V q] at hs
  unfold actualOldNativeOutputBadSites432
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,hx⟩

end Step17Source.Occupied.Marked.OlderReferenceFirst
