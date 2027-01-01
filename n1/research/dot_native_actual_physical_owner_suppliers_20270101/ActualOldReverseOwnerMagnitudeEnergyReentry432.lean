import ActualOldReverseOwnerEnergyReentry432
import ActualFullInnerRawMagnitudeReserve432

/-! Exact old weighted annular reentry with simultaneous strengthened
inner flag magnitude. Preserve the original weighted affine subtraction,
one fixed annular loss c0*t²|owner|/4, actual common t and all physical
rows. E_owner := c0*t²|owner|+μ*t*M, L_owner := c0*t²|owner|/4 supply
the strengthened same-owner reserve with c=c0/2. Genuine common
flagged magnitude lower bound across signed physical channels remains
explicit, as do the actual local numerical and annular inputs.
Source-only, pending native replay. -/
namespace XuGap.ActualOldReverseOwnerEnergyReentry432
open scoped BigOperators Matrix
open ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualNativeCurvatureChord851 ActualAnnularOwnerReserve851
  ActualAnnularAffineReserve851 ActualNativeOwnerRawReserve851
  ActualOwnerEnergyBinding851 ActualOwnerNativeAnchorAffineBind851
  ActualCompulsoryOwnerFinal851 ActualWeightedAnnularNative851
  ActualInnerUnionReserve851 ActualInnerOwnerRefinement851
  ActualSeedOwnerCardinality851 NativeSchwartz ActualGeneratedSeedGeometry851
  ActualSelectedEnergyRoster851 ActualOwnerAllFlaggedMagnitude851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K H:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype H][DecidableEq F][DecidableEq B][DecidableEq C]

theorem actualOldReverseOwnerMagnitudeEnergyReentry432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)
    (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (coarse:H→C→NativeSite m)(compl:H→K→NativeSite m)
    (affF:H→F→Fin 2→Fin 3→ℝ)(affB:H→B→Fin 3→ℝ)
    (selF:H→F→Bool)(selB:H→B→Bool)(w:H→ℝ)
    (hw:∀ h,0≤w h)(hsum:∑h,w h=1)
    (c0 t A E V Dm Dg μ M:ℝ)(hc:0≤c0)(ht:0≤t)(hμ:0≤μ)
    (hSame:∀h,(X h).t=t)
    (hMag:∀h,M≤flaggedMagnitude (X h)
      (rawOwned (actualInnerUnionMask sites r C0) (coarse h)))
    (hLocal:∀ h Cinner, Cinner∈actualInnerOwnersOfFull sites r C0→
      c0*t^2*((actualInnerSeeds sites r Cinner).card:ℝ)+
      μ*t*flaggedMagnitude (X h) (rawOwned (actualInnerMask sites r Cinner) (coarse h))≤
        rawOwner (X h)
          (rawOwned (actualInnerMask sites r Cinner) (fine h))
          (rawOwned (actualInnerMask sites r Cinner) (noise h))
          (rawOwned (actualInnerMask sites r Cinner) (coarse h))
          (rawOwned (actualInnerMask sites r Cinner) (compl h)))
    (hA:0≤A)(hE:0≤E)(hV:0≤V)
    (hcd:∀ h,0≤(X h).cd)(hκ:∀ h,0≤(X h).κ)(hcdc:∀ h,0≤(X h).cdc)
    (hFine:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      chord ((X h).fineGroup p)≤(X h).t ∧ (X h).eval.mask p=true)
    (hFT:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      ∀ i a,|trueFineResidual (X h) p i a|≤A)
    (hFA:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      ∀ i a,|affF h p i a|≤A)
    (hFE:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      ∀ i a,|trueFineResidual (X h) p i a-affF h p i a|≤E)
    (hBT:∀ h b,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (noise h b)=true→
      ∀ a,|trueNoiseResidual (X h) b a|≤A)
    (hBA:∀ h b,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (noise h b)=true→
      ∀ a,|affB h b a|≤A)
    (hBE:∀ h b,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (noise h b)=true→
      ∀ a,|trueNoiseResidual (X h) b a-affB h b a|≤E)
    (hCoarse:∀ h q,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (coarse h q)=true→
      chord ((X h).coarseGroup q)≤(X h).tc)
    (hCarry:∀ h (q:CC C),|carry (X h).eval q|≤V)
    (hMismatch:∀ h q,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (coarse h q)=true→
      ∀ i:Fin 2,∀ a:Fin 3,
        |((X h).eval.Mᵀ *ᵥ eAll (X h).eval) (q,i,a)-(X h).eval.coarse (q,i,a)|≤Dm)
    (hDefect:∀ h q,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (coarse h q)=true→
      ∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix (X h).eval (q,i,a) p|≤Dg)
    (hDelay:∀h,annularPhysicalLoss X
      (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
        fine noise coarse A E V Dm Dg h≤c0*t^2*(nativeOwnerCount sites r C0:ℝ)/4):
    let size:ℝ:=nativeOwnerCount sites r C0
    let out:=outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)
    (∀h,c0*t^2*size+μ*t*M≤rawOwnedEnergy (actualInnerUnionMask sites r C0)
       (fine h) (noise h) (coarse h) (compl h) (X h).eval) ∧
    (-(c0*t^2*size/4)≤
      ∑h,(w h*rawOwnedEnergy out (fine h) (noise h) (coarse h) (compl h) (X h).eval+
        negativeAffine out (physicalAffineAnchor (fine h) (noise h))
          (physicalAffineSelected (selF h) (selB h))
          (weightedPhysicalAffine (w h) (affF h) (affB h)))) ∧
    (c0/2*t^2*size+μ*t*M≤(c0*t^2*size+μ*t*M)-c0*t^2*size/4):=by
  intro size out
  refine ⟨?_,?_,?_⟩
  · intro h
    have hl:=actualFullInnerRawMagnitudeReserve432 (X h) sites r C0
      (fine h) (noise h) (coarse h) (compl h) hr c0 μ
      (fun inner hi=>by simpa only [hSame h] using hLocal h inner hi)
    rw [hSame h] at hl
    calc
      _ ≤ c0*t^2*size+μ*t*flaggedMagnitude (X h) (rawOwned (actualInnerUnionMask sites r C0) (coarse h)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hMag h) (mul_nonneg hμ ht)) _
      _ ≤ _ := hl
  · have ha:=actualWeightedNativeAnnular X out fine noise coarse compl
      affF affB selF selB w hw A E V Dm Dg hA hE hV hcd hκ hcdc
      hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect
    have hd:(∑h:H,w h*annularPhysicalLoss X out fine noise coarse A E V Dm Dg h)≤
        c0*t^2*size/4:=by
      calc
        _≤∑h:H,w h*(c0*t^2*size/4):=Finset.sum_le_sum
          (fun h _=>mul_le_mul_of_nonneg_left (hDelay h) (hw h))
        _=_:=by rw [←Finset.sum_mul,hsum,one_mul]
    exact (neg_le_neg hd).trans ha
  · have hp:0≤c0*t^2*size:=mul_nonneg (mul_nonneg hc (sq_nonneg t)) (Nat.cast_nonneg _)
    nlinarith only [hp]
end
end XuGap.ActualOldReverseOwnerEnergyReentry432
#print axioms XuGap.ActualOldReverseOwnerEnergyReentry432.actualOldReverseOwnerMagnitudeEnergyReentry432
