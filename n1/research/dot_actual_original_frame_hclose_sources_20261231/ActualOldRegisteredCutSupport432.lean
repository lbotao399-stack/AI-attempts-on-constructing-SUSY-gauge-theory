import ActualPhysicalRowMatrixRegistration432
import ActualOldSignedNativeParentRadius432
import ActualFirstPhysicalCoverRectangle432

/-! Exact original ordinary registered matrix support: nonzero finite lift
summand supplies its true integer displacement and physical route cutoff.
Mixed M_f uses copied Ubar and centered offset, never a new shortest path.
Source-only, independent of corrected T scalar identities. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeSiteEndStep432(cut:Paper.Lattice N)(x:Site N.val)(e:Step):
    siteEquiv N cut (stepEnd x e)=actualOccupiedPaperEnd (siteEquiv N cut x) e:=by
  rcases e with i|i
  · exact advance_equal N cut x i
  · change siteEquiv N cut (retreat x i)=siteEquiv N cut x-Paper.unitStep i
    have he:=advance_equal N cut (retreat x i) i
    rw [advance_retreat] at he
    rw [he]
    abel

theorem actualOldNativeSiteEndRoute432(cut:Paper.Lattice N)(x:Site N.val)(p:List Step):
    siteEquiv N cut (endSigned x p)=actualOccupiedPaperRouteEnd (siteEquiv N cut x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons e p ih=>
    simp only [endSigned,actualOccupiedPaperRouteEnd]
    rw [ih,actualOldNativeSiteEndStep432]

theorem actualOldCanonicalSiteNativeLift432(cut:Paper.Lattice N)(x:Site N.val)(z:LiftVector):
    torusShift (toNativeSite x) z=toNativeSite (endSigned x (canonicalRoute z)):=by
  have he:=actualOldNativeSiteEndRoute432 cut x (canonicalRoute z)
  rw [actualPhysicalCanonicalEndCover432] at he
  funext i
  have hi:=congrFun he i
  rw [site_apply,actualPhysicalCoverPoint432,site_apply] at hi
  simp only [torusShift,toNativeSite,←finEquiv_cast]
  exact (add_right_cancel (b:=cut i+1) (by simpa [add_assoc,add_left_comm,add_comm] using hi.symm))

theorem actualOldCanonicalGaugeCoefficientSupport432{A B:Type}
    (F:FlatSymbol A B)(U:Config N.val)(cut:Paper.Lattice N)(R:ℕ)
    (x y:Site N.val)(a:A)(b:B)(ca cb:Fin 3)
    (hn:actualCanonicalGaugeCoefficient F U R x y a b ca cb≠0):
    nativeSupDist (toNativeSite x) (toNativeSite y)≤R:=by
  classical
  by_contra h
  apply hn
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u _
  let z:=boundedLiftVector R u
  by_cases he:(canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y
  · exfalso
    apply h
    apply Nat.find_min' (existsRadius _ _)
    exact ⟨z,(actualOldCanonicalSiteNativeLift432 cut x z).trans (congrArg toNativeSite he.2),
      fun i=>by
        unfold z boundedLiftVector
        have hi: (u i).val<2*R+1:=(u i).isLt
        omega⟩
  · simp [z,he]

theorem actualOldRegisteredMfSupport432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(Ubar:Config N.val)(R:ℕ)(x:Site N.val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (hn:registeredOrdinaryMf S step c Ubar R x y a b ca cb≠0):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y)≤R/step.L+1:=by
  classical
  by_contra h
  apply hn
  unfold registeredOrdinaryMf
  apply Finset.sum_eq_zero
  intro u _
  let z:=boundedLiftVector R u
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  by_cases hc:registeredCellHit (nativeCenteredParent step.L x) z y
  · simp only [hc,if_true]
    unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    by_cases hl:(canonicalRoute (registeredMixedDisplacement step.L r z)).length≤R
    · exfalso
      apply h
      apply Nat.find_min' (existsRadius _ _)
      refine ⟨z,funext hc,?_⟩
      intro i
      have h1:|(step.L:ℤ)*z i-r i|≤(R:ℤ):=by
        rw [canonicalRoute_length] at hl
        have hle:((registeredMixedDisplacement step.L r z i).natAbs)≤R:=
          (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans hl
        exact_mod_cast hle
      have h2:|r i|<(step.L:ℤ):=by
        unfold r actualCenteredMidResidue
        have hi:((registeredResidue step.L step.hL x) i).val<step.L:=
          ((registeredResidue step.L step.hL x) i).isLt
        omega
      have hh: (step.L:ℤ)*|z i|<(R:ℤ)+(step.L:ℤ):=by
        rw [←abs_of_nonneg (show (0:ℤ)≤step.L by positivity),←abs_mul]
        have he:=abs_add ((step.L:ℤ)*z i-r i) (r i)
        ring_nf at he
        linarith
      have hpos:0<(step.L:ℤ):=by exact_mod_cast step.hL
      have hdiv:|z i|≤(R:ℤ)/(step.L:ℤ)+1:=by
        have hR:=Int.emod_lt_of_pos (R:ℤ) hpos
        have hEq:=Int.emod_add_ediv (R:ℤ) (step.L:ℤ)
        by_contra! hh'
        nlinarith
      exact_mod_cast hdiv
    · simp [z,r,hl]
  · simp [z,r,hc]

end
end Step17Source.Occupied.Marked
