import ActualOldSameLevelWeakCutRowColumn432
import ActualOldRegisteredMixedAbsoluteSums432

/-! Exact physical mixed M_f cut minus whole uncut flat:
true centered residue r and projected parent u; actual retained
path displacement Lz−r, never a shorter torus representative. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)

theorem actualOldMixedCutImpliesLiftCube432(r:MidResidue step.L)(z:LiftVector)(R:ℕ)
    (h:(canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L r) z)).length≤R):
    ∀i,(z i).natAbs≤R:=by
  intro i
  rw [canonicalRoute_length] at h
  have hi:((registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z) i).natAbs≤R:=
    (Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans h
  have hr:((actualCenteredMidResidue step.L r) i).natAbs<step.L:=by
    unfold actualCenteredMidResidue
    have hri:=(r i).isLt
    have hL:=step.hL
    omega
  have hL:0<(step.L:ℤ):=by exact_mod_cast step.hL
  unfold registeredMixedDisplacement at hi
  by_contra hz
  have hzi:(R:ℤ)<|(z i)|:=by exact_mod_cast (lt_of_not_ge hz)
  have hA:|(step.L:ℤ)*z i-actualCenteredMidResidue step.L r i|≤R:=by exact_mod_cast hi
  have hB:|actualCenteredMidResidue step.L r i|<step.L:=by exact_mod_cast hr
  have hT:=abs_add ((step.L:ℤ)*z i-actualCenteredMidResidue step.L r i)
    (actualCenteredMidResidue step.L r i)
  rw [sub_add_cancel,abs_mul,abs_of_pos hL] at hT
  have hp:=mul_le_mul_of_nonneg_left (show (R:ℤ)+1≤|z i| by omega) hL.le
  nlinarith

theorem actualOldMixedCanonicalCutFullLift432(U:Config N.val)(R:ℕ)
    (x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo)(ca cb:Fin 3):
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    registeredOrdinaryMf S step row U R x y a b ca cb=
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent step.L x) z y then
        actualOrdinaryMfPhysicalPath S step row r z U R x
          (canonicalRoute (registeredMixedDisplacement step.L r z)) a b ca cb else 0:=by
  classical
  dsimp only
  let r:=registeredResidue step.L step.hL x
  let bank:Finset LiftVector:=Finset.univ.image (boundedLiftVector R)
  have hs:∀z∉bank,¬(canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L r) z)).length≤R:=by
    intro z hz h
    obtain ⟨u,hu⟩:=actualOldBoundedLiftSurjOnCube432 R z
      (actualOldMixedCutImpliesLiftCube432 step r z R h)
    exact hz (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩)
  rw [tsum_eq_sum (s:=bank) (fun z hz=>by
    simp [actualOrdinaryMfPhysicalPath,actualPrescribedGaugePathCoefficient,hs z hz,r])]
  unfold registeredOrdinaryMf bank
  rw [Finset.sum_image (fun u _ v _ h=>boundedLiftVector_injective R h)]
  rfl

def actualOldMixedDiffWeight432(r:MidResidue step.L)(a b:HistDoubledTwo)
    (R0:ℕ)(δ:ℝ)(z:LiftVector):ℝ:=
  |actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualOrdinaryMfCell S step row
    (actualCenteredMidResidue step.L r))) z a b|*
    (if (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z)).length≤R0
      then 2*(canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z)).length*δ else 2)

theorem actualOldMixedDiffWeightNonneg432(r:MidResidue step.L)(a b:HistDoubledTwo)(R0:ℕ)
    (δ:ℝ)(hδ:0≤δ)(z:LiftVector):
    0≤actualOldMixedDiffWeight432 S step row r a b R0 δ z:=by
  unfold actualOldMixedDiffWeight432
  split <;> positivity

theorem actualOldMixedWeakCutDiffEntry432(U:Config N.val)(R R0:ℕ)(hR:R0≤R)
    (x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo)(ca cb:Fin 3)(δ:ℝ)(hδ:0≤δ)
    (hWeak:∀z:LiftVector,registeredCellHit (nativeCenteredParent step.L x) z y→
      (canonicalRoute (registeredMixedDisplacement step.L
        (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)).length≤R0→
      ∀e∈actualRouteReads x (canonicalRoute (registeredMixedDisplacement step.L
        (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)),chord (U e)≤δ)
    (hAbs:Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row
        (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)))) z a b|))
    (hW:Summable (actualOldMixedDiffWeight432 S step row (registeredResidue step.L step.hL x) a b R0 δ)):
    |registeredOrdinaryMf S step row U R x y a b ca cb-
      actualOldUncutFlatMf432 S step row x y a b ca cb|≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent step.L x) z y then
        actualOldMixedDiffWeight432 S step row (registeredResidue step.L step.hL x) a b R0 δ z else 0:=by
  classical
  rw [actualOldMixedCanonicalCutFullLift432]
  unfold actualOldUncutFlatMf432
  let r:=registeredResidue step.L step.hL x
  let sym:=restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))
  let p:=fun z:LiftVector=>canonicalRoute (registeredMixedDisplacement step.L
    (actualCenteredMidResidue step.L r) z)
  let hit:=fun z:LiftVector=>registeredCellHit (nativeCenteredParent step.L x) z y
  let f:=fun z:LiftVector=>if hit z then actualPrescribedGaugePathCoefficient sym z U R x (p z) a b ca cb else 0
  let g:=fun z:LiftVector=>if hit z then actualPhysicalFourierCoefficient sym z a b*
    (if ca=cb then 1 else 0) else 0
  have hf:Summable f:=by
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases h:hit z <;> by_cases h0:(p z).length≤R <;>
      simp [f,h,actualPrescribedGaugePathCoefficient,h0,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (actualOldGaugeTransportAbs432 _ _ _ _ _)
  have hg:Summable g:=by
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases h:hit z <;> by_cases hc:ca=cb <;> simp [g,h,hc,Real.norm_eq_abs]
  change |(∑'z,f z)-(∑'z,g z)|≤_
  rw [←tsum_sub hf hg]
  have hs:Summable (fun z:LiftVector=>if hit z then
      actualOldMixedDiffWeight432 S step row r a b R0 δ z else 0):=by
    apply Summable.of_norm_bounded hW
    intro z
    by_cases h:hit z <;> simp [h,Real.norm_eq_abs,
      abs_of_nonneg (actualOldMixedDiffWeightNonneg432 S step row r a b R0 δ hδ z)]
  refine (norm_tsum_le_tsum_norm (hf.sub hg)).trans ?_
  apply tsum_le_tsum (fun z=>?_) (hf.sub hg).norm hs
  by_cases h:hit z
  · by_cases h0:(p z).length≤R0
    · have hlocal:=actualOldWeakRetainedPathCoefficient432 sym z U R x (p z) a b ca cb δ hδ
        (hWeak z h h0)
      simpa [f,g,h,actualOldMixedDiffWeight432,h0,h0.trans hR,p,sym,r,Real.norm_eq_abs] using hlocal
    · by_cases h1:(p z).length≤R
      · have htr:=actualOldGaugeTransportAbs432 U x (p z) ca cb
        have h2:|gaugeTransportEntry U x (p z) ca cb-(if ca=cb then 1 else 0)|≤2:=by
          exact (abs_sub _ _).trans (by by_cases hd:ca=cb <;> simp [hd] <;> linarith)
        simp [f,g,h,actualPrescribedGaugePathCoefficient,h1,h0,actualOldMixedDiffWeight432,p,sym,r,
          Real.norm_eq_abs,←mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      · have hval:=actualOldWholeOmittedPathCoefficient432 sym z U R x (p z) a b ca cb
          (lt_of_not_ge h1)
        simpa [f,g,h,actualOldMixedDiffWeight432,h0,p,sym,r,Real.norm_eq_abs] using
          hval.trans (by linarith [abs_nonneg (actualPhysicalFourierCoefficient sym z a b)])
  · simp [f,g,h,hit]

end
end Step17Source.Occupied.Marked
