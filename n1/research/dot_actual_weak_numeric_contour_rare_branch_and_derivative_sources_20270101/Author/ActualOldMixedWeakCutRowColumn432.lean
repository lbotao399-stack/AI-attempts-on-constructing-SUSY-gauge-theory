import ActualOldMixedWeakCutDifference432

/-! Actual mixed physical weak cut row/column with complete omitted
lifts. Fixed fine row uses one true residue. Fixed coarse column
uses each actual centered parent/child residue at most once, including
periodic wrap. No other fine volume. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairPathCompatibility851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (U:Config N.val)(R R0:ℕ)(hR:R0≤R)(δ:ℝ)(hδ:0≤δ)
local notation "r" x => registeredResidue step.L step.hL x
local notation "weight" d a b => actualOldMixedDiffWeight432 S step row d a b R0 δ
local notation "path" x z => canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (r x)) z)
variable (hAbs:∀r:MidResidue step.L,∀a b,Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))) z a b|))
variable (hW:∀r:MidResidue step.L,∀a b,Summable (weight r a b))

private theorem actualOldMixedEndpointWeightSummable432(x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo):
    Summable (fun z:LiftVector=>if registeredCellHit (nativeCenteredParent step.L x) z y then
      weight (r x) a b z else 0):=by
  apply Summable.of_norm_bounded (hW (r x) a b)
  intro z
  by_cases h:registeredCellHit (nativeCenteredParent step.L x) z y <;>
    simp [h,Real.norm_eq_abs,abs_of_nonneg (actualOldMixedDiffWeightNonneg432 S step row (r x) a b R0 δ hδ z)]

theorem actualOldMixedWeakCutRow432(x:Site N.val)(a:HistDoubledTwo)(ca:Fin 3)
    (hWeak:∀z:LiftVector,(path x z).length≤R0→∀e∈actualRouteReads x (path x z),chord (U e)≤δ):
    (∑y:Site M.val,∑b:HistDoubledTwo,∑cb:Fin 3,
      |registeredOrdinaryMf S step row U R x y a b ca cb-
        actualOldUncutFlatMf432 S step row x y a b ca cb|)≤
      3*(∑b:HistDoubledTwo,∑'z:LiftVector,weight (r x) a b z):=by
  classical
  calc
    _≤∑y:Site M.val,∑b:HistDoubledTwo,∑cb:Fin 3,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent step.L x) z y then weight (r x) a b z else 0:=
      Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum
        (fun cb _=>actualOldMixedWeakCutDiffEntry432 S step row U R R0 hR x y a b ca cb δ hδ
          (fun z _ hz=>hWeak z hz) (hAbs (r x) a b) (hW (r x) a b))))
    _=3*(∑b:HistDoubledTwo,∑y:Site M.val,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent step.L x) z y then weight (r x) a b z else 0):=by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      rw [Finset.sum_comm,←Finset.mul_sum]
    _=_:=by
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [←tsum_sum (fun y _=>actualOldMixedEndpointWeightSummable432 S step row R0 δ hδ hW x y a b)]
      congr 1
      funext z
      simp_rw [actualOldMixedCellHitUniqueEq432]
      simp [Finset.sum_ite_eq',Finset.mem_univ]

theorem actualOldMixedWeakCutCol432(hNM:N.val=step.L*M.val)(y:Site M.val)(b:HistDoubledTwo)(cb:Fin 3)
    (hWeak:∀x:Site N.val,∀z:LiftVector,registeredCellHit (nativeCenteredParent step.L x) z y→
      (path x z).length≤R0→∀e∈actualRouteReads x (path x z),chord (U e)≤δ):
    (∑x:Site N.val,∑a:HistDoubledTwo,∑ca:Fin 3,
      |registeredOrdinaryMf S step row U R x y a b ca cb-
        actualOldUncutFlatMf432 S step row x y a b ca cb|)≤
      3*(∑a:HistDoubledTwo,∑d:MidResidue step.L,∑'z:LiftVector,weight d a b z):=by
  classical
  calc
    _≤∑x:Site N.val,∑a:HistDoubledTwo,∑ca:Fin 3,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent step.L x) z y then weight (r x) a b z else 0:=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun a _=>Finset.sum_le_sum
        (fun ca _=>actualOldMixedWeakCutDiffEntry432 S step row U R R0 hR x y a b ca cb δ hδ
          (hWeak x) (hAbs (r x) a b) (hW (r x) a b))))
    _=3*(∑a:HistDoubledTwo,∑x:Site N.val,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent step.L x) z y then weight (r x) a b z else 0):=by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      rw [Finset.sum_comm,←Finset.mul_sum]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro a _
      rw [←tsum_sum (fun x _=>actualOldMixedEndpointWeightSummable432 S step row R0 δ hδ hW x y a b)]
      rw [←tsum_sum (fun d _=>hW d a b)]
      apply tsum_le_tsum (fun z=>?_) (summable_sum (fun x _=>
        actualOldMixedEndpointWeightSummable432 S step row R0 δ hδ hW x y a b))
        (summable_sum (fun d _=>hW d a b))
      let X:=Finset.univ.filter (fun x:Site N.val=>registeredCellHit (nativeCenteredParent step.L x) z y)
      have hi:∀x∈X,∀x'∈X,r x=r x'→x=x':=by
        intro x hx x' hx' he
        exact actualOldMixedParentResidueInject432 (step:=step) hNM y z
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2 he
      rw [←Finset.sum_filter]
      change (∑x∈X,weight (r x) a b z)≤_
      rw [←Finset.sum_image hi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _ _=>actualOldMixedDiffWeightNonneg432 S step row d a b R0 δ hδ z)

end
end Step17Source.Occupied.Marked
