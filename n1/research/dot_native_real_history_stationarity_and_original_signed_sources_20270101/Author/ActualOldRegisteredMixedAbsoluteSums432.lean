import ActualOldRegisteredSameLevelAbsoluteSums432
import ActualOldRegisteredBoxColumnPrice432

/-! Actual physical mixed M_f finite cut row/column occurrence
sums. Fine row fixes its true centered residue; coarse column
uses exactly one parent per lift and one site per each actual
residue. The centered physical injection includes periodic seam.
No extra alias or volume. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualCenteredCellLabelCount851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
def actualOldMixedCoeffWeight432(r:MidResidue step.L)(z:LiftVector)(a b:HistDoubledTwo):ℝ:=
  |actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))) z a b|

theorem actualOldMixedEntryAbs432(U:Config N.val)(R:ℕ)(x:Site N.val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3):
    |registeredOrdinaryMf S step row U R x y a b ca cb|≤
    ∑u:Fin 4→Fin (2*R+1),if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
      actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b else 0:=by
  classical
  unfold registeredOrdinaryMf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro u _
  dsimp
  split
  · rename_i hhit
    unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    split
    · rw [abs_mul]
      simp only [if_pos hhit,actualOldMixedCoeffWeight432]
      exact (mul_le_mul_of_nonneg_left (actualOldGaugeTransportAbs432 U x _ ca cb)
        (abs_nonneg _)).trans_eq (mul_one _)
    · simp [hhit,actualOldMixedCoeffWeight432]
  · simp

theorem actualOldMixedEndpointUnique432(p:NativeSite M.val)(z:LiftVector)(y y':Site M.val)
    (h:registeredCellHit p z y)(h':registeredCellHit p z y'):y=y':=by
  apply actualOldNativeSiteInjective432 (M:=M)
  funext i
  exact (h i).symm.trans (h' i)

theorem actualOldMixedPhysicalRowAbs432(U:Config N.val)(R:ℕ)(x:Site N.val)
    (a:HistDoubledTwo)(ca:Fin 3):
    ∑y:Site M.val,∑b:HistDoubledTwo,∑cb:Fin 3,
      |registeredOrdinaryMf S step row U R x y a b ca cb|≤
    3*(∑u:Fin 4→Fin (2*R+1),∑b:HistDoubledTwo,
      actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b):=by
  classical
  have hh:∀u:Fin 4→Fin (2*R+1),∀b:HistDoubledTwo,
    (∑y:Site M.val,if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
      actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b else 0)≤
      actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b:=by
    intro u b
    let s:=Finset.univ.filter (fun y:Site M.val=>registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y)
    have hs:s.card≤1:=by
      apply Finset.card_le_one.mpr
      intro y hy y' hy'
      exact actualOldMixedEndpointUnique432 _ _ y y' (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy').2
    rw [←Finset.sum_filter]
    change (∑y∈s,_)≤_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (abs_nonneg _)).trans_eq (one_mul _)
  calc
    _≤∑y:Site M.val,∑b:HistDoubledTwo,∑cb:Fin 3,∑u:Fin 4→Fin (2*R+1),
      if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
        actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b else 0:=
      Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun cb _=>
        actualOldMixedEntryAbs432 S step row U R x y a b ca cb)))
    _=∑u:Fin 4→Fin (2*R+1),∑b:HistDoubledTwo,∑cb:Fin 3,∑y:Site M.val,
      if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
        actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b else 0:=by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site M.val)))]
      rw [Finset.sum_comm]
    _≤_:=by
      simp_rw [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (hh u b) (by norm_num))

theorem actualOldMixedParentResidueInject432(hNM:N.val=step.L*M.val)(y:Site M.val)(z:LiftVector):
    Set.InjOn (registeredResidue step.L step.hL (n:=N.val))
      {x:Site N.val|registeredCellHit (nativeCenteredParent step.L x) z y}:=by
  intro x hx x' hx' hr
  apply nativeCenteredDigitInjective step.L step.hL hNM
  apply Prod.ext
  · funext i
    have hh: nativeCenteredParent (m:=M.val) step.L x i+(z i:ZMod M.val)=
        nativeCenteredParent (m:=M.val) step.L x' i+(z i:ZMod M.val):=(hx i).trans (hx' i).symm
    exact add_right_cancel hh
  · exact hr

theorem actualOldMixedOneLiftColumn432(hNM:N.val=step.L*M.val)(y:Site M.val)(z:LiftVector)(a b:HistDoubledTwo):
    (∑x:Site N.val,if registeredCellHit (nativeCenteredParent step.L x) z y then
      actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b else 0)≤
    ∑r:MidResidue step.L,actualOldMixedCoeffWeight432 S step row r z a b:=by
  classical
  rw [←Finset.sum_filter]
  let s:=Finset.univ.filter (fun x:Site N.val=>registeredCellHit (nativeCenteredParent step.L x) z y)
  let d:=registeredResidue step.L step.hL (n:=N.val)
  have hinj:∀x∈s,∀x'∈s,d x=d x'→x=x':=by
    intro x hx x' hx' he
    exact actualOldMixedParentResidueInject432 (step:=step) hNM y z
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2 he
  change (∑x∈s,actualOldMixedCoeffWeight432 S step row (d x) z a b)≤_
  rw [←Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)

theorem actualOldMixedPhysicalColumnAbs432(hNM:N.val=step.L*M.val)(U:Config N.val)(R:ℕ)(y:Site M.val)
    (b:HistDoubledTwo)(cb:Fin 3):
    ∑x:Site N.val,∑a:HistDoubledTwo,∑ca:Fin 3,
      |registeredOrdinaryMf S step row U R x y a b ca cb|≤
    3*(∑u:Fin 4→Fin (2*R+1),∑a:HistDoubledTwo,∑r:MidResidue step.L,
      actualOldMixedCoeffWeight432 S step row r (boundedLiftVector R u) a b):=by
  classical
  calc
    _≤∑x:Site N.val,∑a:HistDoubledTwo,∑ca:Fin 3,∑u:Fin 4→Fin (2*R+1),
      if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
        actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b else 0:=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun ca _=>
        actualOldMixedEntryAbs432 S step row U R x y a b ca cb)))
    _=∑u:Fin 4→Fin (2*R+1),∑a:HistDoubledTwo,∑ca:Fin 3,∑x:Site N.val,
      if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
        actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) (boundedLiftVector R u) a b else 0:=by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site N.val)))]
      rw [Finset.sum_comm]
    _≤_:=by
      simp_rw [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left
        (actualOldMixedOneLiftColumn432 S step row hNM y (boundedLiftVector R u) a b) (by norm_num))

end
end Step17Source.Occupied.Marked
