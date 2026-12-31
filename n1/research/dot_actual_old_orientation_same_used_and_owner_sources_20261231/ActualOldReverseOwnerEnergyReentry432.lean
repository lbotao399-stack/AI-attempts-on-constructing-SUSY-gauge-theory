import OriginalActualWeightedAnnularNative851
import OriginalActualGeneratedOwnerData851
import OriginalActualInnerUnionReserve851
import OriginalActualGeneratedAffineMask851

/-! The physical old reverse owner energy reentry, before β.
The actual six row families X.eval and selected affine rows,
same channel weights and same owner masks. No separate hInner,
hAnn or hReserve assumption: use actual inner-component source
and annular physical row budgets from Corollary10.4. The actual
corrected row suppliers in the mathematical note are required;
this is source-only, no native replay. -/
namespace XuGap.ActualOldReverseOwnerEnergyReentry432
open scoped BigOperators Matrix
open ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualNativeCurvatureChord851 ActualAnnularOwnerReserve851
  ActualAnnularAffineReserve851 ActualNativeOwnerRawReserve851
  ActualOwnerEnergyBinding851 ActualOwnerNativeAnchorAffineBind851
  ActualCompulsoryOwnerFinal851 ActualWeightedAnnularNative851
  ActualInnerUnionReserve851 ActualInnerOwnerRefinement851
  ActualSeedOwnerCardinality851 NativeSchwartz ActualGeneratedSeedGeometry851
  ActualSelectedEnergyRoster851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K H:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype H][DecidableEq F][DecidableEq C]

theorem actualOldReverseOwnerEnergyReentry432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)
    (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (coarse:H→C→NativeSite m)(compl:H→K→NativeSite m)
    (affF:H→F→Fin 2→Fin 3→ℝ)(affB:H→B→Fin 3→ℝ)
    (selF:H→F→Bool)(selB:H→B→Bool)(w:H→ℝ)
    (hw:∀ h,0≤w h)(hsum:∑h,w h=1)
    (c0 t A E V Dm Dg:ℝ)(hc:0≤c0)
    (hLocal:∀ h Cinner, Cinner∈actualInnerOwnersOfFull sites r C0→
      c0*t^2*((actualInnerSeeds sites r Cinner).card:ℝ)≤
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
    (∀h,c0*t^2*size≤rawOwnedEnergy (actualInnerUnionMask sites r C0)
       (fine h) (noise h) (coarse h) (compl h) (X h).eval) ∧
    (-(c0*t^2*size/4)≤
      ∑h,(w h*rawOwnedEnergy out (fine h) (noise h) (coarse h) (compl h) (X h).eval+
        negativeAffine out (physicalAffineAnchor (fine h) (noise h))
          (physicalAffineSelected (selF h) (selB h))
          (weightedPhysicalAffine (w h) (affF h) (affB h)))) ∧
    (c0/2*t^2*size≤c0*t^2*size-c0*t^2*size/4):=by
  intro size out
  refine ⟨?_,?_,?_⟩
  · intro h
    apply actualFullInnerRawReserve sites r hr C0 (fine h) (noise h) (coarse h) (compl h) (X h).eval c0 t
    intro inner hi
    rw [actualRawOwnedNative]
    exact hLocal h inner hi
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
