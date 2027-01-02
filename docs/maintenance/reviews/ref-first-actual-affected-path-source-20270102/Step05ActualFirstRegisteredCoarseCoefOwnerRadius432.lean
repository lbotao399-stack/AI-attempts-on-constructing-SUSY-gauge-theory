import Step05ActualFirstSignedCompoundRootParent432
import OriginalActualAffectedNativeCoarseSource851
import ActualPhysicalRowMatrixRegistration432

/-! Reconstructed missing literal coarse source support alias.
The actual registered first ellc uses W and cutoff R/(2L),
not raw-fine R or a guessed sparsity. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAffectedNativeCoarseSource851 XuGap.NativeSchwartz
open scoped BigOperators Matrix
variable (N M:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (h:ActualFirstSignedChannel432)
local notation "C"=>RegisteredFace M.val
local notation "RB"=>RegisteredBond M.val
variable (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
  (v:ActualPhysicalRowScalars)(U Ubar:Config(N*2).val)(W:Config M.val)(Q:RB→SU2)(R:ℕ)
local notation "X"=>registeredFirstInput N M hc sc step v cutF cutN U Ubar W Q R
local notation "AnchorC"=>fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1

/-- Original canonical W path between the actual input and output
coarse endpoint; no signed predictor rerun. -/
theorem actualFirstRegisteredCoarseEllOwnerRadius432(p q:C×Fin 3)
    (hne:X.ellc p q≠0):dist (AnchorC p.1) (AnchorC q.1)≤((R/(2*step.L):ℕ):ℝ):=by
  classical
  let Rout:=R/(2*step.L)
  have hterm:∃u:Fin 4→Fin(2*Rout+1),
      let path:=canonicalRoute (boundedLiftVector Rout u)
      path.length≤Rout∧endSigned p.1.1 path=q.1.1:=by
    by_contra! hno
    apply hne
    change registeredOutEll actualHardTwoPoleSplit step (actualFirstSoftRowConstants hc sc)
      W Rout p q=0
    unfold registeredOutEll actualCanonicalGaugeCoefficient
    apply Finset.sum_eq_zero
    intro u _
    simp [hno u]
  obtain ⟨u,hl,he⟩:=hterm
  have hd:=actualFirstNativeCoarseSignedPathRadius432 M p.1.1 (canonicalRoute (boundedLiftVector Rout u))
  rw [he] at hd
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432 cutOut h,actualOldSignedNativeCoordRead432 cutOut h]
  change (nativeSupDist (actualOldNativeSignedCoord432 h (toNativeSite p.1.1))
    (actualOldNativeSignedCoord432 h (toNativeSite q.1.1)):ℝ≤_
  rw [actualOldNativeSignedDistEq432]
  exact hd.trans (by exact_mod_cast hl)

/-- Both native coarse physical vector branches: literal same
face for slot0 and actual ellc physical route for slot1. -/
theorem actualFirstRegisteredCoarseCoefOwnerRadius432(z:C×Fin 3)(q:CC C)
    (hne:coarseCoef X z q≠0):dist (AnchorC z.1) (AnchorC q.1)≤((R/(2*step.L):ℕ):ℝ):=by
  by_cases h0:q.2.1=0
  · have he:z=(q.1,q.2.2):=by
      by_contra hn
      exact hne (by simp [coarseCoef,h0,hn])
    subst z
    simp
  · have he:X.ellc (q.1,q.2.2) z≠0:=by simpa [coarseCoef,h0] using hne
    rw [dist_comm]
    exact actualFirstRegisteredCoarseEllOwnerRadius432 N M cutF cutN cutOut h
      hc sc step v U Ubar W Q R _ _ he

end Step17Source.Occupied.HardTwo
