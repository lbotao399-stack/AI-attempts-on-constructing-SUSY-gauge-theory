import ActualFirstAnnularPrimitive432
import ActualFirstInnerLivePrPrimitiveReserve432
import ActualOldSignedNativeGroupFaceRead432
import OriginalActualGeneratedOwnerMagnitude851

/-! Native source candidate combining generated local and annular
primitive receipts. E and L are explicit computed physical quantities,
not final lower bound inputs. No independent owner count or scalar price
is introduced. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualOwnerEnergyBinding851
  XuGap.ActualOwnerNativeAnchorAffineBind851 XuGap.ActualAnnularOwnerReserve851
  XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualCompulsoryOwnerFinal851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.ActualGeneratedOwnerData851
  XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz
  XuGap.ActualFirstAnnularPrimitive432
open scoped BigOperators
variable {Y Seed F B C K H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B]
 [Fintype C][Fintype K][Fintype H][Fintype De][Fintype Tag][Fintype Pr]
 [DecidableEq F][DecidableEq B][DecidableEq C]
variable {nf nc:ℕ}[NeZero nf][NeZero nc]
variable (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
 (owner:originalFullSeedComponent851 sites r)
 (X:H→Input (n:=nf)(m:=nc)(F:=F)(B:=B)(C:=C)(K:=K))
 (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)
 (w:H→ℝ)(sf:H→F→Bool)(sb:H→B→Bool)
 (af mf:H→F→Fin 2→Fin 3→ℝ)(ab mb:H→B→Fin 3→ℝ)
 (β:ℂ)(frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
 (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)
 (kindPr:Pr→OriginalShortMandatoryKind851)
 (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)
 (t c0 μ Mag:ℝ)
local notation "inner" => actualInnerUnionMask sites r owner
local notation "outer" => outerOwner inner (nativeFullH200Mask sites r owner)
local notation "m" => (nativeOwnerCount sites r owner:ℝ)
variable (ann:AnnularPrimitives X outer fine noise coarse af ab w)
local notation "loss" => generatedAnnularLoss X outer fine noise coarse af ab w ann

/-- Local reserve must be obtained from actualFirstInnerLivePrPrimitiveReserve432;
the common magnitude from actualOldRegisteredInputSignedOwnerMagnitude432.
The weighted annular bound is generated internally from its primitive
actual six-row family. The remaining delay is a bound on the explicitly
computed finite annular SUM, not the final energy reserve. -/
def actualFirstGeneratedOwnerPrimitiveNumerics432
    (ht:0<t)(hc0:0≤c0)(hμ:0≤μ)(hMag:0≤Mag)
    (hT:∀h,(X h).t=t)
    (hM:∀h,ownedFlaggedMagnitude (X h) inner (coarse h)=Mag)
    (hLocal:∀h A,A∈actualInnerOwnersOfFull sites r owner→
      c0/8*(X h).t^2*((actualInnerSeeds sites r A).card:ℝ)+
        μ/8*(X h).t*ownedFlaggedMagnitude (X h) (actualInnerMask sites r A) (coarse h)≤
      rawOwnedEnergy (actualInnerMask sites r A) (fine h) (noise h) (coarse h) (compl h) (X h).eval)
    (hAnnPaid:loss≤c0/32*t^2*m)
    (G P H0 Bf Bd Bt:ℝ)
    (hG:0≤G)(hP:0≤P)(hH:0≤H0)
    (hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀d∈generatedDetRows sites r owner anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r owner kindPr anchorsPr,‖profile l‖≤1)
    (hl0:∀l∈generatedLikelihoodRows sites r owner anchorsTag,0≤likelihood l)
    (hl:∀l∈generatedLikelihoodRows sites r owner anchorsTag,likelihood l≤Real.exp H0)
    (hF:((generatedFrozenRows sites r owner frozen fsite).card:ℝ)≤Bf*m)
    (hD:((generatedDetRows sites r owner anchorsDe).card:ℝ)≤Bd*m)
    (hRt:((generatedLikelihoodRows sites r owner anchorsTag).card:ℝ)≤Bt*m)
    (hAbsorb:G*Bf+P*Bd+H0*Bt≤β.re*(c0/16)*t^2/2):
    GeneratedOwnerNumerics sites r owner fine noise coarse compl
      (fun h=>physicalAffineAnchor (fine h) (noise h)) (fun h=>(X h).eval) w
      (fun h=>physicalAffineSelected (sf h) (sb h))
      (fun h=>weightedPhysicalAffine (w h) (af h) (ab h))
      (fun h=>weightedPhysicalAffine (w h) (mf h) (mb h))
      β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile (c0/16) t where
  E:=c0/8*t^2*m+μ/8*t*Mag
  L:=loss
  G:=G
  P:=P
  H0:=H0
  Bf:=Bf
  Bd:=Bd
  Bt:=Bt
  hInner:=by
    intro h
    have hh:=actualFullInnerRawReserveMagnitude (X h) sites r hr owner
      (fine h) (noise h) (coarse h) (compl h) (c0/8) (μ/8) (hLocal h)
    rw [hT h,hM h] at hh
    exact hh
  hAnn:=generatedAnnularLower X outer fine noise coarse compl af ab sf sb w ann
  hReserve:=by
    have hs:0≤c0/32*t^2*m:=mul_nonneg (mul_nonneg (div_nonneg hc0 (by norm_num)) (sq_nonneg _)) (by positivity)
    have hm:0≤μ/8*t*Mag:=mul_nonneg (mul_nonneg (div_nonneg hμ (by norm_num)) ht.le) hMag
    linarith only [hAnnPaid,hs,hm]
  hG:=hG
  hP:=hP
  hH:=hH
  hsg:=hsg
  hdet:=hdet
  hfactor:=hfactor
  hl0:=hl0
  hl:=hl
  hF:=hF
  hD:=hD
  hT:=hRt
  hAbsorb:=hAbsorb

/-- All of the weaker native magnitude coefficient μ/8 is retained
after the ordinary annular loss and c0/16 seed reserve. -/
theorem actualFirstPrimitiveMagnitudeLeftover432
    (hc0:0≤c0)(hAnnPaid:loss≤c0/32*t^2*m):
    (c0/16)*t^2*m+μ/8*t*Mag≤c0/8*t^2*m+μ/8*t*Mag-loss := by
  have hs:0≤c0/32*t^2*m:=mul_nonneg (mul_nonneg (div_nonneg hc0 (by norm_num)) (sq_nonneg _)) (by positivity)
  linarith only [hAnnPaid,hs]

end Step17Source.Occupied.HardTwo
