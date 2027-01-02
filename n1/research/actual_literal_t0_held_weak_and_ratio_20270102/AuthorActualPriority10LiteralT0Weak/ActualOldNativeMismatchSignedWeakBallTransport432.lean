import ActualOldNativeAffineSignedCenteredParent432
import ActualOldNativeSignedStoredPredecessorRadiusCore432
import ActualOldNativeWeakCutSupport432
import ActualOldNativeAffineSignedWeakGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
noncomputable section
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (h:ActualOldNativeAffineChannel432)(hOdd:step.L%2=1)
variable (q:PS M.val)(D:ℕ)
include hNM hOdd in
theorem actualOldNativeMismatchSignedFineWeakRead432(e:Link N.val)
    (he:e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D):
    actualOldNativeAffineSignedStored432 h e∈actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite (actualOldNativeAffineSignedSite432 h q)) (D+1):=by
  let p:=physicalParent (m:=M.val) step.L e.1
  let z:=actualOldNativeAffineSignedSite432 h e.1
  have hp:toNativeSite p=nativeCenteredParent step.L e.1:=by
    funext j
    exact fromNativeSiteCoord _ j
  have hz:toNativeSite (actualOldNativeAffineSignedSite432 h p)=nativeCenteredParent step.L z:=by
    rw [←actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM h e.1]
    funext j
    exact fromNativeSiteCoord _ j
  have hd:nativeSupDist (toNativeSite q) (toNativeSite p)≤D:=by
    rw [hp]
    exact (Finset.mem_filter.mp he).2
  have hmain:nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h q))
       (nativeCenteredParent (m:=M.val) step.L z)≤D:=by
    rw [←hz]
    exact (actualOldNativeAffineSignedSupDistLe432 h q p).trans hd
  have hmove:dist (nativeCenteredParent (m:=M.val) step.L z)
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
    by_cases hh:h.2 e.2=true
    · simp [actualOldNativeAffineSignedStored432,z,hh]
    · have hf:h.2 e.2=false:=Bool.eq_false_iff.mpr hh
      simpa [actualOldNativeAffineSignedStored432,z,hf,stepEnd] using
        actualOldNativeParentStepDist432 step.L hNM z (.inr (h.1 e.2))
  have hm:nativeSupDist (nativeCenteredParent (m:=M.val) step.L z)
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
    change (nativeSupDist _ _:ℝ)≤(1:ℝ) at hmove
    exact_mod_cast hmove
  unfold actualOldFineParentWeakSet432
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(actualOldNativeWeakSupTriangle432 _ _ _).trans (add_le_add hmain hm)⟩

theorem actualOldNativeMismatchSignedCoarseWeakRead432(e:Link M.val)
    (he:e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q) D):
    actualOldNativeAffineSignedStored432 h e∈actualOldCoarseWeakSet432 (M:=M)
      (toNativeSite (actualOldNativeAffineSignedSite432 h q)) (D+1):=by
  have hd:nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D:=(Finset.mem_filter.mp he).2
  have hh:=(actualOldNativeAffineSignedSupDistLe432 h q e.1).trans hd
  have hm:=actualOldNativeSignedStoredPredecessorRadius432 (M:=M) h e
  unfold actualOldCoarseWeakSet432
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(actualOldNativeWeakSupTriangle432 _ _ _).trans (add_le_add hh hm)⟩

/- One same original physical proof gauge supplies signed fine/coarse
weak balls. The genuine stored predecessor costs only one parent cell.
The fine lift of the same coarse gauge is preserved by odd-L exact
signed centered parent compatibility. -/
include hNM hOdd in
theorem actualOldNativeMismatchSignedWeakBallTransport432
    (U Ubar:Config N.val)(W:Config M.val)(g0:PS M.val→SU2)(δ:ℝ)
    (hU:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite (actualOldNativeAffineSignedSite432 h q)) (D+1),
        chord (actualOldLocalGaugeField432 (fun x=>g0 (physicalParent step.L x)) U e)≤δ)
    (hUb:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite (actualOldNativeAffineSignedSite432 h q)) (D+1),
        chord (actualOldLocalGaugeField432 (fun x=>g0 (physicalParent step.L x)) Ubar e)≤δ)
    (hW:∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite (actualOldNativeAffineSignedSite432 h q)) (D+1),
        chord (actualOldLocalGaugeField432 g0 W e)≤δ):
    let g:=g0∘actualOldNativeAffineSignedSite432 h
    let gf:=fun x:PS N.val=>g (physicalParent (m:=M.val) step.L x)
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf (actualOldNativeAffineSignedField432 U h) e)≤δ)∧
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf (actualOldNativeAffineSignedField432 Ubar h) e)≤δ)∧
    (∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 W h) e)≤δ):=by
  intro g gf
  have hgf:gf=(fun x:PS N.val=>g0 (physicalParent (m:=M.val) step.L x))∘actualOldNativeAffineSignedSite432 h:=by
    funext x
    change g0 (actualOldNativeAffineSignedSite432 h (physicalParent step.L x))=
      g0 (physicalParent step.L (actualOldNativeAffineSignedSite432 h x))
    rw [actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM]
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [hgf,actualOldNativeAffineSignedWeakChord432]
    exact hU _ (actualOldNativeMismatchSignedFineWeakRead432 step hNM h hOdd q D e he)
  · intro e he
    rw [hgf,actualOldNativeAffineSignedWeakChord432]
    exact hUb _ (actualOldNativeMismatchSignedFineWeakRead432 step hNM h hOdd q D e he)
  · intro e he
    rw [actualOldNativeAffineSignedWeakChord432]
    exact hW _ (actualOldNativeMismatchSignedCoarseWeakRead432 h q D e he)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchSignedFineWeakRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchSignedCoarseWeakRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchSignedWeakBallTransport432
