import ActualOldSignedPhysicalFaceIncident432
import OriginalActualOutputBadMagnitudeCoverage851
import OriginalActualInnerUnionMagnitude851

/-! Physical flagged-face magnitude is genuinely the same across
fixed signed channels: each flagged lower face is counted once
and its oriented initial vertex lies in the SAME actual inner
owner. The physical chord rebind is the true source field
receipt (actual signed native/Paper face theorem), not an
arbitrary equal chart coordinate. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851
  XuGap.NativeSchwartz
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local notation "H" => ActualFirstSignedChannel432

/-- Two actual incident flagged vertices with their true chosen
seed labels belong to the same inner 20r component. -/
theorem actualOldIncidentFlagSameInner432
    {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite N.val))
    (r:ℝ)(hr:1≤r)(x y:NativeSite N.val)(s t:Seed)
    (hx:x∈sites s)(hy:y∈sites t)(hd:dist x y≤2):
    actualInnerOwner sites r s=actualInnerOwner sites r t:=by
  by_cases h:s=t
  · simp [h]
  · apply SimpleGraph.ConnectedComponent.eq.mpr
    exact SimpleGraph.Adj.reachable ⟨h,x,hx,y,hy,hd.trans (by linarith)⟩

theorem actualOldIncidentFlagInnerMaskEq432
    {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite N.val))
    (r:ℝ)(hr:1≤r)(A:ActualInnerComponent sites r)
    (x y:NativeSite N.val)(s t:Seed)(hx:x∈sites s)(hy:y∈sites t)(hd:dist x y≤2):
    actualInnerMask sites r A x=actualInnerMask sites r A y:=by
  have hst:=actualOldIncidentFlagSameInner432 sites r hr x y s t hx hy hd
  have hms:actualInnerMask sites r (actualInnerOwner sites r s) x=true:=
    (actualInnerMaskMem sites r _ x).mpr ⟨s,rfl,x,hx,by simp; linarith⟩
  have hmt:actualInnerMask sites r (actualInnerOwner sites r t) y=true:=
    (actualInnerMaskMem sites r _ y).mpr ⟨t,rfl,y,hy,by simp; linarith⟩
  by_cases hxA:actualInnerMask sites r A x=true
  · have hA:=actualInnerMasksDisjoint sites r (by linarith) A _ x hxA hms
    rw [hxA,hA,hst,hmt]
  · have hyA:actualInnerMask sites r A y≠true:=by
      intro h
      have hA:=actualInnerMasksDisjoint sites r (by linarith) A _ y h hmt
      rw [hA,←hst] at hxA
      exact hxA hms
    simp [Bool.eq_false_of_not_eq_true hxA,Bool.eq_false_of_not_eq_true hyA]

theorem actualOldIncidentFlagFullMaskEq432
    {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite N.val))
    (r:ℝ)(hr:1≤r)(C0:originalFullSeedComponent851 sites r)
    (x y:NativeSite N.val)(s t:Seed)(hx:x∈sites s)(hy:y∈sites t)(hd:dist x y≤2):
    actualInnerUnionMask sites r C0 x=actualInnerUnionMask sites r C0 y:=by
  apply Bool.eq_iff_iff.mpr
  rw [actualInnerUnionMem,actualInnerUnionMem]
  constructor <;>
    rintro ⟨A,hA,hv⟩ <;>
    refine ⟨A,hA,?_⟩
  · rw [←actualOldIncidentFlagInnerMaskEq432 sites r hr A x y s t hx hy hd]
    exact hv
  · rw [actualOldIncidentFlagInnerMaskEq432 sites r hr A x y s t hx hy hd]
    exact hv

variable {n:ℕ}[NeZero n]
variable {F B K:Type}[Fintype F][Fintype B][Fintype K][DecidableEq F][DecidableEq B]

/-- Any actual incident physical vertex of a flagged canonical
positive face is literally a chosen Bad output seed. -/
theorem actualOldFlaggedIncidentSeed432
    (X:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite N.val))
    (hBad:Bad=actualOutputBadSites X)
    (sites:actualChosenSeeds Sf Sn Bad→Finset (NativeSite N.val))
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:NativeSite N.val,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (q:RegisteredFace N.val)(hq:X.tc<chord (X.coarseGroup q))(y:Site N.val)
    (hy:y∈actualOldPhysicalRegisteredFaceIncident432 q):
    ∃s:actualChosenSeeds Sf Sn Bad,toNativeSite y∈sites s:=by
  classical
  have hinc:toNativeSite y∈outputFaceIncident X q:=by
    obtain ⟨hx,hμ,hν⟩:=hShape q
    simp only [actualOldPhysicalRegisteredFaceIncident432,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [outputFaceIncident,hx,hμ,hν]
  have hyBad:toNativeSite y∈Bad:=by
    rw [hBad]
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,hinc⟩
  let s:actualChosenSeeds Sf Sn Bad:=⟨Sum.inr (Sum.inr (toNativeSite y)),by
    simp [actualChosenSeeds,hyBad]⟩
  exact ⟨s,by rw [hFlag s _ rfl]; simp⟩

theorem actualOldSignedFlaggedOwnerMask432
    (X:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite N.val))
    (hBad:Bad=actualOutputBadSites X)
    (sites:actualChosenSeeds Sf Sn Bad→Finset (NativeSite N.val))
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:NativeSite N.val,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (r:ℝ)(hr:1≤r)(C0:originalFullSeedComponent851 sites r)
    (cut:Paper.Lattice N)(h:H)(f:RegisteredFace N.val)
    (hq:X.tc<chord (X.coarseGroup (actualOldSignedNativeFace432 cut h f))):
    actualInnerUnionMask sites r C0 (actualOldSignedCoarseAnchor432 cut h f.1)=
      actualInnerUnionMask sites r C0 (toNativeSite (actualOldSignedNativeFace432 cut h f).1):=by
  let F0:=actualOldSignedNativeFace432 cut h f
  let y:=actualOldSignedNativeOrientedStart432 cut h f.1
  have hy:y∈actualOldPhysicalRegisteredFaceIncident432 F0:=actualOldSignedNativeFaceIncident432 cut h f
  have hx:F0.1∈actualOldPhysicalRegisteredFaceIncident432 F0:=by simp [actualOldPhysicalRegisteredFaceIncident432]
  obtain ⟨s,hs⟩:=actualOldFlaggedIncidentSeed432 X Sf Sn Bad hBad sites hFlag hShape F0 hq y hy
  obtain ⟨t,ht⟩:=actualOldFlaggedIncidentSeed432 X Sf Sn Bad hBad sites hFlag hShape F0 hq F0.1 hx
  have hd:dist (toNativeSite y) (toNativeSite F0.1)≤2:=by
    rw [dist_comm]
    exact actualOldPhysicalFaceIncidentDistance432 F0 y hy
  exact actualOldIncidentFlagFullMaskEq432 sites r hr C0 _ _ s t hs ht hd

/-- Exact actual channel magnitude equality, taking the already
proved actual Paper↔native chord rebind as the single source
receipt. Distinct physical positive face equivalence, true flag
incidence, and actual oriented owner mask all used. -/
theorem actualOldSignedOwnedFlaggedMagnitude432
    (X Xh:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite N.val))
    (hBad:Bad=actualOutputBadSites X)
    (sites:actualChosenSeeds Sf Sn Bad→Finset (NativeSite N.val))
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:NativeSite N.val,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (r:ℝ)(hr:1≤r)(C0:originalFullSeedComponent851 sites r)
    (cut:Paper.Lattice N)(h:H)(ht:Xh.tc=X.tc)
    (hChord:∀f,chord (Xh.coarseGroup f)=chord (X.coarseGroup (actualOldSignedNativeFace432 cut h f))):
    ownedFlaggedMagnitude Xh (actualInnerUnionMask sites r C0)
      (fun f=>actualOldSignedCoarseAnchor432 cut h f.1)=
    ownedFlaggedMagnitude X (actualInnerUnionMask sites r C0) (fun f=>toNativeSite f.1):=by
  classical
  rw [ownedFlaggedMagnitudeUniv,ownedFlaggedMagnitudeUniv]
  rw [←(actualOldSignedNativeFaceEquiv432 cut h).sum_comp (fun f:RegisteredFace N.val=>
    if actualInnerUnionMask sites r C0 (toNativeSite f.1) then
      if X.tc<chord (X.coarseGroup f) then chord (X.coarseGroup f) else 0 else 0)]
  apply Finset.sum_congr rfl
  intro f _
  change (if actualInnerUnionMask sites r C0 (actualOldSignedCoarseAnchor432 cut h f.1) then
      if Xh.tc<chord (Xh.coarseGroup f) then chord (Xh.coarseGroup f) else 0 else 0)=_
  rw [ht,hChord]
  by_cases hq:X.tc<chord (X.coarseGroup (actualOldSignedNativeFace432 cut h f))
  · rw [actualOldSignedFlaggedOwnerMask432 X Sf Sn Bad hBad sites hFlag hShape r hr C0 cut h f hq]
    rfl
  · simp [hq,actualOldSignedNativeFaceEquiv432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSignedOwnedFlaggedMagnitude432
