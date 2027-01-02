import ActualOldNativeWeakCutSupport432
import ActualOldNativeAllChannelSupportRadius432
import ActualOldNativeSignedParentMetric432
import ActualOldNativeSignedFineCenter432
import ActualOldRegisteredMixedEndpointCore432

/-! True finite physical mixed M_f/M_n and ell_c support, on the same
registered Input. The mixed route ends at the actual fine center, not
at an arbitrary coarse representative. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site

include hNM in
theorem actualOldNativeSignedRegisteredMfRadius432
    (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(Ubar:Config N.val)(R:ℕ)
    (x:PS N.val)(y:PS M.val)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:ActualOldNativeAffineChannel432)
    (hn:registeredOrdinaryMf S step row Ubar R x y a b ca cb≠0):
    dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedSite432 h y))≤(R:ℝ)/(step.L:ℝ)+1:=by
  classical
  let path:=fun z:LiftVector=>canonicalRoute (registeredMixedDisplacement step.L
    (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)
  unfold registeredOrdinaryMf actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient at hn
  have hE:∃u:Fin 4→Fin (2*R+1),registeredCellHit (nativeCenteredParent (m:=M.val) step.L x)
    (boundedLiftVector R u) y ∧ (path (boundedLiftVector R u)).length≤R:=by
    by_contra! hNo
    apply hn
    apply Finset.sum_eq_zero
    intro u _
    by_cases hh:registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) (boundedLiftVector R u) y
    · have hb:¬(path (boundedLiftVector R u)).length≤R:=Nat.not_le_of_lt (hNo u hh)
      simp only [path] at hb
      simp [hh,path,hb]
    · simp [hh]
  obtain ⟨u,hu⟩:=hE
  have hEnd:endSigned x (path (boundedLiftVector R u))=XuGap.ActualRepairCompatiblePair851.fineCenter step.L step.hL hNM y:=
    actualOldRegisteredMixedEndpoint432 step hNM x y _ hu.1
  have hReach:=actualOldNativePhysicalReachSup432 x (XuGap.ActualRepairCompatiblePair851.fineCenter step.L step.hL hNM y) R ⟨_,hu.2,hEnd⟩
  have hdistR:(nativeSupDist (toNativeSite x) (toNativeSite (XuGap.ActualRepairCompatiblePair851.fineCenter step.L step.hL hNM y)):ℝ)≤R:=by exact_mod_cast hReach
  rw [←actualOldNativeSignedFineCenterParent432 step.L step.hL hNM h y]
  have hh := actualOldNativeSignedParentMetric432 step.L step.hL hNM h x (XuGap.ActualRepairCompatiblePair851.fineCenter step.L step.hL hNM y)
  have hh2 := div_le_div_of_nonneg_right hdistR (show (0:ℝ) ≤ (step.L:ℝ) by exact_mod_cast (Nat.le_of_lt step.hL))
  exact hh.trans (by linarith only [hh2])

theorem actualOldNativeSignedSameCoefficientRadius432 {A B:Type}
    (F:FlatSymbol A B)(U:Config M.val)(R:ℕ)(x y:PS M.val)(a:A)(b:B)(ca cb:Fin 3)
    (h:ActualOldNativeAffineChannel432)
    (hn:actualCanonicalGaugeCoefficient F U R x y a b ca cb≠0):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedSite432 h y))≤(R:ℝ):=by
  have hs:=actualOldNativeWeakSameCutSupport432 (n:=M.val) F U R x y a b ca cb hn
  change ((nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
    (toNativeSite (actualOldNativeAffineSignedSite432 h y))):ℝ)≤R
  exact_mod_cast (actualOldNativeAffineSignedSupDistLe432 h x y).trans hs

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedRegisteredMfRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedSameCoefficientRadius432
