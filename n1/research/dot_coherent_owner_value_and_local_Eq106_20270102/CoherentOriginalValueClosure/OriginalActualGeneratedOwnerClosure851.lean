import OriginalActualGeneratedSeedGeometry851
import OriginalActualNativeOwnerSupport851
import Mathlib.Tactic

/-! Original (10.10) actual owner closure using the true CHOSEN seed
component and incident projected vertices. It does not require every
assigned H2 raw row to itself be a seed, nor identify the native
selector metric and the coarse component metric. -/
namespace XuGap.ActualGeneratedOwnerClosure851
open ActualPhysicalRowPriceBinding851 ActualChosenSeedSector851
 ActualInnerOwnerRefinement851 ActualGeneratedSeedGeometry851
 ActualNativeCurvatureChord851 ActualNativeOwnerFineCount851 ActualCompleteFineReserve851
 ActualFailedSelectorWitnessPrice851 ActualNativeFaceSelectorBall851
 ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]{n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def generatedFineOwner (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):Finset F:=
  Finset.univ.filter (fun p=>actualInnerMask (generatedSeedSites X L flag Sf Sn Bad) r A
    (nativeCenteredParent (m:=m) L (X.fx p))=true)

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
theorem actualNearbyChosenFineInOwner (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r b:ℝ)(hr:0≤r)(hb:2*r+b≤20*r)
    (A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r)
    (p q:F)(hp:p∈generatedFineOwner X L flag Sf Sn Bad r A)(hq:q∈Sf)
    (hd:dist (nativeCenteredParent (m:=m) L (X.fx p)) (nativeCenteredParent (m:=m) L (X.fx q))≤b):
    q∈generatedFineOwner X L flag Sf Sn Bad r A:=by
  classical
  let sites:=generatedSeedSites X L flag Sf Sn Bad
  have hp':actualInnerMask sites r A (nativeCenteredParent (m:=m) L (X.fx p))=true:=(Finset.mem_filter.mp hp).2
  obtain ⟨s,hs,y,hy,hpy⟩:=(actualInnerMaskMem sites r A _).mp hp'
  let qs:actualChosenSeeds Sf Sn Bad:=⟨Sum.inl q,by simp [actualChosenSeeds,hq]⟩
  have hqa:generatedSeedAnchor X L flag Sf Sn Bad qs=nativeCenteredParent (m:=m) L (X.fx q):=rfl
  have hqm:generatedSeedAnchor X L flag Sf Sn Bad qs∈sites qs:=actualGeneratedSeedAnchorMem X L flag Sf Sn Bad qs
  have hdist:dist y (generatedSeedAnchor X L flag Sf Sn Bad qs)≤20*r:=by
    rw [hqa]
    linarith [dist_triangle y (nativeCenteredParent (m:=m) L (X.fx p)) (nativeCenteredParent (m:=m) L (X.fx q)),
      dist_comm y (nativeCenteredParent (m:=m) L (X.fx p))]
  have hown:actualInnerOwner sites r qs=actualInnerOwner sites r s:=by
    by_cases h:s=qs
    · rw [h]
    · symm
      apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨h,y,hy,generatedSeedAnchor X L flag Sf Sn Bad qs,hqm,hdist⟩
  have hh:actualInnerMask sites r A (nativeCenteredParent (m:=m) L (X.fx q))=true:=by
    apply (actualInnerMaskMem sites r A _).mpr
    exact ⟨qs,hown.trans hs,generatedSeedAnchor X L flag Sf Sn Bad qs,hqm,by rw [hqa,dist_self]; positivity⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
theorem actualGeneratedOwnerBothClosures (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r b:ℝ)(hr:0≤r)(hb:2*r+b≤20*r)
    (A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r)
    (ht:0<X.t)(hs:0<X.rsel)(hdpos:∀ p q:F,0≤X.df p q)
    (hStrong:∀ p∈generatedFineOwner X L flag Sf Sn Bad r A,∀ q∈S X,
       dist (nativeCenteredParent (m:=m) L (X.fx p)) (nativeCenteredParent (m:=m) L (X.fx q))≤b→q∈Sf)
    (hNearSelector:∀ p q:F,q∈S X→
       X.df p q≤X.rsel*Real.log (chord (X.fineGroup q)/X.t)→
       dist (nativeCenteredParent (m:=m) L (X.fx p)) (nativeCenteredParent (m:=m) L (X.fx q))≤b)
    (hNearTransport:∀ p:F,∀ a:Fin 3,∀ q:F×Fin 3,X.ell (p,a) q≠0→
       dist (nativeCenteredParent (m:=m) L (X.fx p)) (nativeCenteredParent (m:=m) L (X.fx q.1))≤b):
    let Af:=generatedFineOwner X L flag Sf Sn Bad r A
    (∀ p∈D X,p∈Af→∃ q∈S X,q∈Af ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t))) ∧
    (∀ p∈D X∩Af,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉Af→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0):=by
  classical
  dsimp only
  constructor
  · intro p hp hpA
    obtain ⟨q,hq,hbq⟩:=failed_has_strong_witness X.t X.rsel ht hs X.df hdpos
      (fun p=>chord (X.fineGroup p)) p hp
    have hnear:=hNearSelector p q hq (Finset.mem_filter.mp hbq).2
    exact ⟨q,hq,actualNearbyChosenFineInOwner X L flag Sf Sn Bad r b hr hb A p q hpA
      (hStrong p hpA q hq hnear) hnear,hbq⟩
  · intro p hp a q hq hstrong
    by_contra hne
    have hqS:q.1∈S X:=by simp [S,strong,hstrong]
    have hpA: p∈generatedFineOwner X L flag Sf Sn Bad r A:=(Finset.mem_inter.mp hp).2
    have hnear:=hNearTransport p a q hne
    exact hq (actualNearbyChosenFineInOwner X L flag Sf Sn Bad r b hr hb A p q.1
      hpA (hStrong p hpA q.1 hqS hnear) hnear)

/- A strong physical plaquette is actually listed in every nonzero
sector; this uses the true partition profile, not a threshold superset. -/
omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq B] [DecidableEq C] [NeZero m] in
theorem actualStrongChosenFromNonzeroDefault (Sf Tested:Finset F)(χ:ℝ→ℝ)(δ:ℝ)
    (hδ:0<δ)(ht:0<X.t)(hδt:2*δ≤1)(hχ:∀ z,4≤z→χ z=0)
    (hDefault:∀ p∈Tested,p∉Sf→smallProfile χ (δ*X.t) (chord (X.fineGroup p))≠0):
    ∀ q∈Tested, q∈S X→q∈Sf:=by
  intro q hTest hq
  by_contra h
  have hstrong:X.t<chord (X.fineGroup q):=(Finset.mem_filter.mp hq).2
  exact hDefault q hTest h (actualStrongMandatory χ δ X.t _ hδ ht hδt hχ hstrong)

end
end XuGap.ActualGeneratedOwnerClosure851
#print axioms XuGap.ActualGeneratedOwnerClosure851.actualNearbyChosenFineInOwner
#print axioms XuGap.ActualGeneratedOwnerClosure851.actualGeneratedOwnerBothClosures
#print axioms XuGap.ActualGeneratedOwnerClosure851.actualStrongChosenFromNonzeroDefault
