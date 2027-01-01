import ActualCompoundAffineMaskAndAnnular432
import OriginalActualInnerUnionMagnitude851
import OriginalActualGeneratedOwnerMagnitude851

/-! Assemble actual E,L from native inner chosen owner/magnitude and
actual per-channel annular affine prices. The generated mandatory
receiver has no independently supplied complete owner norm.
Ancillary determinant/likelihood/count caps are the genuine selected
chart costs, paid by the same delay. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualOwnerEnergyBinding851
  XuGap.ActualOwnerNativeAnchorAffineBind851 XuGap.ActualAnnularOwnerReserve851
  XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualCompulsoryOwnerFinal851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.ActualGeneratedOwnerData851
  XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz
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
 (t c0 μ Mag:ℝ)(Lh:H→ℝ)

local notation "inner" => actualInnerUnionMask sites r owner
local notation "outer" => outerOwner inner (nativeFullH200Mask sites r owner)

def nativeInnerPrice : ℝ :=
  c0*t^2*(nativeOwnerCount sites r owner:ℝ)+μ*t*Mag

def nativeAnnularPrice : ℝ := ∑h,w h*Lh h

/-- Exact construction. hLocal is the actual inner-owner raw bound
from OriginalActualLocalOwnerClosureRawMagnitude851 (same physical
Input.eval and chosen count), not a new full hInner assumption.
hAnn is per native Cor10.4 channel after its selected affine square.
The common magnitude equality is separately actual physical channel
face reindex (not assumed equal raw gauge geometry). -/
def nativeGeneratedOwnerNumerics
    (ht:0<t)(hc0:0≤c0)(hμ:0≤μ)(hMag:0≤Mag)
    (hT:∀h,(X h).t=t)(hw:∀h,0≤w h)
    (hM:∀h,ownedFlaggedMagnitude (X h) inner (coarse h)=Mag)
    (hLocal:∀h A,A∈actualInnerOwnersOfFull sites r owner→
      c0*(X h).t^2*((actualInnerSeeds sites r A).card:ℝ)+
        μ*(X h).t*ownedFlaggedMagnitude (X h) (actualInnerMask sites r A) (coarse h)≤
      rawOwnedEnergy (actualInnerMask sites r A) (fine h) (noise h) (coarse h) (compl h) (X h).eval)
    (hAnn:∀h,-Lh h≤rawOwner (X h) (rawOwned outer (fine h))
      (rawOwned outer (noise h)) (rawOwned outer (coarse h)) (rawOwned outer (compl h))-
        fineAffineSub (rawOwned outer (fine h)) (af h) (sf h)-
        noiseAffineSub (rawOwned outer (noise h)) (ab h) (sb h))
    (hAnnPaid:∑h,w h*Lh h≤(c0/2)*t^2*(nativeOwnerCount sites r owner:ℝ))
    (G P H0 Bf Bd Bt:ℝ)
    (hG:0≤G)(hP:0≤P)(hH:0≤H0)
    (hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀d∈generatedDetRows sites r owner anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r owner kindPr anchorsPr,‖profile l‖≤1)
    (hl0:∀l∈generatedLikelihoodRows sites r owner anchorsTag,0≤likelihood l)
    (hl:∀l∈generatedLikelihoodRows sites r owner anchorsTag,likelihood l≤Real.exp H0)
    (hF:((generatedFrozenRows sites r owner frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites r owner:ℝ))
    (hD:((generatedDetRows sites r owner anchorsDe).card:ℝ)≤Bd*(nativeOwnerCount sites r owner:ℝ))
    (hRt:((generatedLikelihoodRows sites r owner anchorsTag).card:ℝ)≤Bt*(nativeOwnerCount sites r owner:ℝ))
    (hAbsorb:G*Bf+P*Bd+H0*Bt≤β.re*(c0/2)*t^2/2):
    GeneratedOwnerNumerics sites r owner fine noise coarse compl
      (fun h=>physicalAffineAnchor (fine h) (noise h)) (fun h=>(X h).eval) w
      (fun h=>physicalAffineSelected (sf h) (sb h))
      (fun h=>weightedPhysicalAffine (w h) (af h) (ab h))
      (fun h=>weightedPhysicalAffine (w h) (mf h) (mb h))
      β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile (c0/2) t where
  E:=nativeInnerPrice sites r owner t c0 μ Mag
  L:=nativeAnnularPrice w Lh
  G:=G
  P:=P
  H0:=H0
  Bf:=Bf
  Bd:=Bd
  Bt:=Bt
  hInner:=by
    intro h
    have hh:=actualFullInnerRawReserveMagnitude (X h) sites r hr owner
      (fine h) (noise h) (coarse h) (compl h) c0 μ (hLocal h)
    rw [hT h,hM h] at hh
    exact hh
  hAnn:=actualWeightedAnnularOwner outer X fine noise coarse compl w sf sb af ab Lh hw hAnn
  hReserve:=by unfold nativeInnerPrice nativeAnnularPrice; nlinarith only [hAnnPaid,mul_nonneg (mul_nonneg hμ ht.le) hMag]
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

/-- Magnitude reserve is retained completely after the ordinary
annular loss, rather than spent a second time on ancillary prices. -/
theorem actualNativeMagnitudeLeftover (hAnnPaid:∑h,w h*Lh h≤(c0/2)*t^2*(nativeOwnerCount sites r owner:ℝ)):
    (c0/2)*t^2*(nativeOwnerCount sites r owner:ℝ)+μ*t*Mag≤
      nativeInnerPrice sites r owner t c0 μ Mag-nativeAnnularPrice w Lh:=by
  unfold nativeInnerPrice nativeAnnularPrice
  linarith only [hAnnPaid]

#print axioms nativeGeneratedOwnerNumerics
#print axioms actualNativeMagnitudeLeftover
end Step17Source.Occupied.HardTwo
