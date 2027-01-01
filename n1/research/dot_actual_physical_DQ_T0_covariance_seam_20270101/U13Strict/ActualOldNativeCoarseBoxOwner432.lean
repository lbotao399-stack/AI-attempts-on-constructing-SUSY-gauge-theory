import ActualOldNativeCoarseBoxRoster432
import ActualOldNativeAffectedSectorProfile432
import ActualOldNativeWeakCutSupport432

/-! Exact original (10.14) component registration for same coarse
transport row, true physical Box and stored boundary. Nonzero
original sector supplies mandatory large seed tests. A genuine
assigned anchor lies within 2r of its component; adding actual
cut support and Box radius ≤18r keeps same actual 20r component. -/
noncomputable section
namespace XuGap.ActualInnerOwnerRefinement851
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
theorem actualOldNativeSeedWithinBoxSameInner432(sites:Seed→Finset X)(r ρ:ℝ)(hr:0≤r)(hρ:ρ≤18*r)
    (A:ActualInnerComponent sites r)(x:X)(hA:actualInnerMask sites r A x=true)
    (t:Seed)(z:X)(hz:z∈sites t)(hd:dist x z≤ρ):
    actualInnerOwner sites r t=A:=by
  obtain ⟨s,hs,y,hy,hxy⟩:=(actualInnerMaskMem sites r A x).1 hA
  have he:actualInnerOwner sites r t=actualInnerOwner sites r s:=by
    by_cases h:t=s
    · rw [h]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨h,z,hz,y,hy,by linarith [dist_triangle z x y,dist_comm z x]⟩
  exact he.trans hs
end XuGap.ActualInnerOwnerRefinement851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualInnerOwnerRefinement851
 XuGap.ActualChosenSeedSector851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "C"=>RegisteredFace M.val
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val

def actualOldNativeCoarseTransportCoef432(q:CC C)(z:C×Fin 3):ℝ:=by
  classical
  exact if q.2.1=0 then if z=(q.1,q.2.2) then Real.sqrt (X).cdc else 0
    else (X).ellc (q.1,q.2.2) z

theorem actualOldNativeCoarseTransportSupport432(q:CC C)(z:C×Fin 3)
    (h:actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut q z≠0):
    nativeSupDist (toNativeSite q.1.1) (toNativeSite z.1.1)≤cut/step.L:=by
  classical
  unfold actualOldNativeCoarseTransportCoef432 at h
  split at h
  · split at h
    next he=>rw [he,nativeSupSelf];exact Nat.zero_le _
    next _=>exact False.elim (h rfl)
  · exact actualOldNativeWeakSameCutSupport432
      (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot))
      W (cut/step.L) q.1.1 z.1.1 q.1.2 z.1.2 q.2.2 z.2 h

theorem actualOldNativeBoundaryAnchorNear432(q:C)(b:B)(h:b∈actualOldNativeCoarseBoundarySet432 q):
    nativeSupDist (toNativeSite q.1) (toNativeSite b.1)≤1:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
  fin_cases i
  · simp [actualOldNativeCoarseBoundaryRead432,nativeSupSelf]
  · simpa [actualOldNativeCoarseBoundaryRead432,endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 q.1 [(.inl (orderedFaceAxis q.2 0))]
  · simpa [actualOldNativeCoarseBoundaryRead432,endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 q.1 [(.inl (orderedFaceAxis q.2 1))]
  · simp [actualOldNativeCoarseBoundaryRead432,nativeSupSelf]

theorem actualOldNativeCoarseBoxTransportOwners432
    (Sf:Finset F)(Sn:Finset B){Flag:Type}[Fintype Flag][DecidableEq Flag]
    (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
    (A:ActualInnerComponent (generatedSeedSites X step.L flag Sf Sn Bad) r)(χ:ℝ→ℝ)(aF aN t T:ℝ)(R:ℕ)
    (hr:0≤r)(hR:((cut/step.L:ℕ):ℝ)+R≤18*r)(hN:((cut/step.L:ℕ):ℝ)+1≤18*r)
    (haF:0<aF)(haN:0<aN)(ht:2*aF≤t)(hT:2*aN≤T)(hχ:∀z,4≤z→χ z=0)
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN≠0):
    ∀q∈actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A,
    ∀z:C×Fin 3,∀i:Fin 2,∀a:Fin 3,
      actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut (q,i,a) z≠0→
      (∀p∈actualOldNativeRegisteredFineBox432 step.L R z.1,t<chord ((X).fineGroup p)→
        p∈actualOldNativeInnerFineComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A) ∧
      (∀b∈actualOldNativeCoarseBoundarySet432 z.1,T<chord ((X).noiseGroup b)→
        b∈actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A):=by
  classical
  obtain ⟨hFs,hNs⟩:=actualOldNativeOriginalSectorSmallFactors432 S step row v U Ubar W Q cut Sf Sn χ aF aN h
  intro q hq z i a hz
  have hMask:actualInnerMask (generatedSeedSites X step.L flag Sf Sn Bad) r A (toNativeSite q.1)=true:=(Finset.mem_filter.mp hq).2
  have hd0:dist (toNativeSite q.1) (toNativeSite z.1.1)≤(cut/step.L:ℕ):=
    by
      change (nativeSupDist (toNativeSite q.1) (toNativeSite z.1.1):ℝ)≤((cut/step.L:ℕ):ℝ)
      exact_mod_cast actualOldNativeCoarseTransportSupport432 S step row v U Ubar W Q cut (q,i,a) z hz
  constructor
  · intro p hp hpt
    have hSf:p∈Sf:=by
      by_contra hn
      exact hFs p hn (actualOldNativeMandatoryVeryLarge432 χ aF t _ haF ht hχ hpt)
    let seed:=actualOldNativeInnerFineSeed432 Sf Sn Bad p hSf
    let y:=nativeCenteredParent (m:=M.val) step.L p.1
    have hy:y∈generatedSeedSites X step.L flag Sf Sn Bad seed:=by
      change y∈physicalFineIncident X step.L p
      exact Finset.mem_insert_self _ _
    have hd1:dist (toNativeSite z.1.1) y≤R:=by
      change (nativeSupDist (toNativeSite z.1.1) y:ℝ)≤R
      rw [actualOldNativeWeakSupSymm432]
      exact_mod_cast (Finset.mem_filter.mp hp).2
    have hd:dist (toNativeSite q.1) y≤18*r:=le_trans (dist_triangle _ _ _) (le_trans (add_le_add hd0 hd1) hR)
    have ho:=actualOldNativeSeedWithinBoxSameInner432 (generatedSeedSites X step.L flag Sf Sn Bad) r (18*r) hr le_rfl A
      (toNativeSite q.1) hMask seed y hy hd
    exact Finset.mem_filter.mpr ⟨hSf,⟨hSf,ho⟩⟩
  · intro b hb hbt
    have hSn:b∈Sn:=by
      by_contra hn
      exact hNs b hn (actualOldNativeMandatoryVeryLarge432 χ aN T _ haN hT hχ hbt)
    let seed:=actualOldNativeInnerNoiseSeed432 Sf Sn Bad b hSn
    let y:=toNativeSite b.1
    have hy:y∈generatedSeedSites X step.L flag Sf Sn Bad seed:=by
      change y∈physicalNoiseIncident X b
      exact Finset.mem_insert_self _ _
    have hd1:dist (toNativeSite z.1.1) y≤1:=by
      change (nativeSupDist (toNativeSite z.1.1) y:ℝ)≤1
      exact_mod_cast actualOldNativeBoundaryAnchorNear432 z.1 b hb
    have hd:dist (toNativeSite q.1) y≤18*r:=le_trans (dist_triangle _ _ _) (le_trans (add_le_add hd0 hd1) hN)
    have ho:=actualOldNativeSeedWithinBoxSameInner432 (generatedSeedSites X step.L flag Sf Sn Bad) r (18*r) hr le_rfl A
      (toNativeSite q.1) hMask seed y hy hd
    exact Finset.mem_filter.mpr ⟨hSn,⟨hSn,ho⟩⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseTransportSupport432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxTransportOwners432
