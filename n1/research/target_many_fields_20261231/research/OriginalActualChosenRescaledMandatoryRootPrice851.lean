import OriginalActualChosenRareRootReserve851
import OriginalActualGeneratedOwnerData851
import Mathlib.Tactic

/-! Direct actual original seed mandatory product root-price client, including the retained flagged-owner exponential reserve.
Use the genuine GeneratedOwnerNumerics bound of the literal selected
owner, then the exact typed physical root mass. No independent
owner activity/seed cardinal envelope is supplied. Other ordinary
decorations and the actual selected Gaussian integral remain separate. -/
namespace XuGap.ActualTypedSeedBall851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
 ActualSeedOwnerCardinality851 NativeSchwartz ActualGeneratedOwnerData851
 ActualGeneratedOwnerModulus851 ActualSixPhysicalRows851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance :PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}
variable {F B C K A H Fr De Tag Pr:Type}
 [Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

theorem actualChosenRescaledMandatoryRootPrice
    (hL:0<L)(hn:n=L*m)(hr:0≤r)
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)(coarse:H→C→NativeSite m)
    (compl:H→K→NativeSite m)(affine:H→A→NativeSite m)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite m)(sg:ℂ)
    (anchorsDe:De→Finset (NativeSite m))(anchorsTag:Tag→Finset (NativeSite m))
    (anchorsPr:Pr→Finset (NativeSite m))(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)(c t:ℝ)
    (hβ:0≤β.re)(hw:∀h,0≤w h)(hsum:∑h,w h=1)
    (hNoInner:∀(owner:ChosenOwner L Sf Sn Bad r) h p,
      actualInnerUnionMask (chosenIncidence L Sf Sn Bad) r owner (affine h p)=true→selected h p=false)
    (hNum:∀owner:ChosenOwner L Sf Sn Bad r,
      GeneratedOwnerNumerics (chosenIncidence L Sf Sn Bad) r owner fine noise coarse compl affine
        D w selected cur mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile c t)
    (O:Finset (ChosenOwner L Sf Sn Bad r))(x:NativeSite m)
    (hx:∀owner∈O,∃a:owner,x∈originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r a.val)
    (lam:ℝ)(hlam:0≤lam)(ha:0≤β.re*c*t^2/2-lam)
    (hD:2*(seedBoundNat L (1000*r+4):ℝ)^2≤Real.exp ((β.re*c*t^2/2-lam)/2))
    (hA:2*(seedBoundNat L (500*r+2):ℝ)≤Real.exp ((β.re*c*t^2/2-lam)/2)):
    (∑owner∈O,Real.exp lam*‖actualGeneratedOwnerProduct (chosenIncidence L Sf Sn Bad) r owner fine noise coarse compl affine
      D w selected cur mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖)
      ≤Real.exp (-(β.re*c*t^2/2-lam)/2):=by
  classical
  let a:=β.re*c*t^2/2
  have hbound(owner:ChosenOwner L Sf Sn Bad r):
    ‖actualGeneratedOwnerProduct (chosenIncidence L Sf Sn Bad) r owner fine noise coarse compl affine
        D w selected cur mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤
      Real.exp (-a*(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner:ℝ)):=by
    have h:=(hNum owner).bound hr hβ hw hsum (hNoInner owner)
    convert h using 1
    unfold a
    congr 1
    ring
  calc
    _≤∑owner∈O,Real.exp lam*Real.exp (-a*(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner:ℝ)):=
      Finset.sum_le_sum (fun owner _=>mul_le_mul_of_nonneg_left (hbound owner) (Real.exp_nonneg _))
    _≤_:=actualChosenRescaledRootMass hL hn hr O x hx a lam hlam ha hD hA

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.actualChosenRescaledMandatoryRootPrice
