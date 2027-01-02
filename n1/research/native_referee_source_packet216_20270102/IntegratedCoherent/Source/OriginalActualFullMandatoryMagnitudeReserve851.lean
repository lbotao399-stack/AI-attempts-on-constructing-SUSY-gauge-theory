import OriginalActualFullPhysicalMandatoryFlagReserve851
import OriginalActualGeneratedOwnerMagnitude851

/-! Literal same-held full obligatory product: sum actual per-owner
physical flagged magnitudes with the same owner roster used by the
original compulsory product. A packet magnitude tilt spends this
reserve, leaving the original seed-count decay. Source-only candidate;
actual magnitude ownership and strengthened per-owner E-L are required. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851
 ActualGeneratedOwnerModulus851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

theorem actualFullMandatoryMagnitudeReserve
    (hr:0≤G.r)(β:ℂ)(hβ:0≤β.re)(c t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hLamBound:lam≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hPacket:letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),M owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:Z)
    (hNum:∀owner,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀owner,c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
      (hNum owner).E-(hNum owner).L):
    letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
    Real.exp (lam*packet)*
      ‖∏owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ)):=by
  classical
  let O:=Finset.univ.image (originalFullSeedOwner851 G.sites G.r)
  let a:=β.re*c*t^2/2
  let b:=β.re*μ*t/2
  have hp:‖∏owner∈O,
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-a*(Fintype.card Seed:ℝ))*Real.exp (-b*(∑ owner∈O,M owner)):=by
    rw [norm_prod]
    calc
      _≤∏owner∈O,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)-b*M owner):=by
        apply Finset.prod_le_prod
        · intro owner _; positivity
        · intro owner _
          have h:=(hNum owner).boundMagnitude μ (M owner) hμ (hM owner) ht (hN owner) (hMag owner)
            hr hβ hw hsum (hNoInner owner)
          refine h.trans_eq ?_
          apply congrArg Real.exp
          unfold a b
          ring
      _=(∏owner∈O,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)))*
          (∏owner∈O,Real.exp (-b*M owner)):=by
        rw [←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro owner _
        rw [←Real.exp_add]
        congr 1
        ring
      _=_:=by
        rw [show (∏owner∈O,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)))=
          Real.exp (-a*(Fintype.card Seed:ℝ)) from actualOwnerProductPrice G.sites G.r a]
        rw [←Real.exp_sum,←Finset.mul_sum]
  have hsumM:0≤∑owner∈O,M owner:=Finset.sum_nonneg (fun owner _=>hM owner)
  have hLamBound':lam≤b:=hLamBound
  have hPacket':packet≤∑owner∈O,M owner:=hPacket
  have hh:lam*packet≤b*(∑owner∈O,M owner):=
    (mul_le_mul_of_nonneg_left hPacket' hlam).trans (mul_le_mul_of_nonneg_right hLamBound' hsumM)
  change Real.exp (lam*packet)*_≤Real.exp (-a*(Fintype.card Seed:ℝ))
  calc
    _≤Real.exp (lam*packet)*(Real.exp (-a*(Fintype.card Seed:ℝ))*
        Real.exp (-b*(∑owner∈O,M owner))):=mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
    _=Real.exp (-a*(Fintype.card Seed:ℝ))*Real.exp (lam*packet-b*(∑owner∈O,M owner)):=by
      rw [show lam*packet-b*(∑owner∈O,M owner)=lam*packet+(-b*(∑owner∈O,M owner)) by ring,
        Real.exp_add]
      ring
    _≤Real.exp (-a*(Fintype.card Seed:ℝ))*1:=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hh)) (Real.exp_nonneg _)
    _=_:=by ring

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullMandatoryMagnitudeReserve
