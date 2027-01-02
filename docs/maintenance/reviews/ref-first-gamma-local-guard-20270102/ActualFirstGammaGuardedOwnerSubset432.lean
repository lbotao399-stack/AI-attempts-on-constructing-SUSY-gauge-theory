import OriginalActualFullPhysicalMandatoryFlagReserve851
import Mathlib.Tactic
import OriginalActualGeneratedOwnerMagnitude851

/-! Exact local subset of already chosen global full owner products.
No new seed graph, chart, covariance or profile selection. Guard
uses local products ONLY and original global owner counts. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851
 ActualGeneratedOwnerModulus851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
 ActualCompulsoryScalarProduct851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

local notation "P" => fun (β:ℂ)(z:Z) owner=>
  actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
    (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
    G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
    (V.detLog z) (V.likelihood z) (V.profile z)

def actualFirstGammaMandatoryLive432
    (O:Finset(originalFullSeedComponent851 G.sites G.r))(β:ℂ)(z:Z):Prop:=
  (∏ o∈O,P β z o)≠0

theorem actualFirstGammaOwnerProductLive432
    (O:Finset(originalFullSeedComponent851 G.sites G.r))(β:ℂ)(z:Z)
    (live:actualFirstGammaMandatoryLive432 G V O β z)
    (o:originalFullSeedComponent851 G.sites G.r)(ho:o∈O):
    P β z o≠0:=by
  classical
  intro h
  exact live (Finset.prod_eq_zero ho h)

theorem actualFirstGammaOwnerProfileLive432
    (O:Finset(originalFullSeedComponent851 G.sites G.r))(β:ℂ)(z:Z)
    (live:actualFirstGammaMandatoryLive432 G V O β z)
    (o:originalFullSeedComponent851 G.sites G.r)(ho:o∈O)
    (p:Pr)(hp:p∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr):
    V.profile z p≠0:=by
  classical
  have hn:=actualFirstGammaOwnerProductLive432 G V O β z live o ho
  rw [actualGeneratedOwnerProductExact] at hn
  intro h
  apply hn
  rw [compulsorySc,Finset.prod_eq_zero hp h,mul_zero,zero_mul,zero_mul]

theorem actualFirstGammaOwnerLikelihoodLive432
    (O:Finset(originalFullSeedComponent851 G.sites G.r))(β:ℂ)(z:Z)
    (live:actualFirstGammaMandatoryLive432 G V O β z)
    (o:originalFullSeedComponent851 G.sites G.r)(ho:o∈O)
    (p:Tag)(hp:p∈generatedLikelihoodRows G.sites G.r o G.anchorsTag):
    V.likelihood z p≠0:=by
  classical
  have hn:=actualFirstGammaOwnerProductLive432 G V O β z live o ho
  rw [actualGeneratedOwnerProductExact] at hn
  intro h
  apply hn
  rw [Finset.prod_eq_zero hp (show (V.likelihood z p:ℂ)=0 by exact_mod_cast h),mul_zero,zero_mul]

theorem actualFirstGammaMandatoryMagnitudeReserve432
    (O:Finset (originalFullSeedComponent851 G.sites G.r))(hr:0≤G.r)(β:ℂ)(hβ:0≤β.re)(c t μ λ packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤λ)(hλ:λ≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner∈O,0<nativeOwnerCount G.sites G.r owner)
    (hPacket:packet≤∑ owner∈O,M owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:Z)
    (hNum:∀owner∈O,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀owner (ho:owner∈O),c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
      (hNum owner ho).E-(hNum owner ho).L):
    Real.exp (λ*packet)*
      ‖∏owner∈O,
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-(β.re*c*t^2/2)*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ))):=by
  classical
  let a:=β.re*c*t^2/2
  let b:=β.re*μ*t/2
  have hp:‖∏owner∈O,
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-a*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ)))*Real.exp (-b*(∑ owner∈O,M owner)):=by
    rw [norm_prod]
    calc
      _≤∏owner∈O,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)-b*M owner):=by
        apply Finset.prod_le_prod
        · intro owner _; positivity
        · intro owner ho
          have h:=(hNum owner ho).boundMagnitude μ (M owner) hμ (hM owner) ht (hN owner ho) (hMag owner ho)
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
          Real.exp (-a*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ))) by
            rw [←Real.exp_sum,←Finset.mul_sum]]
        rw [←Real.exp_sum,←Finset.mul_sum]
  have hsumM:0≤∑owner∈O,M owner:=Finset.sum_nonneg (fun owner _=>hM owner)
  have hλ':λ≤b:=hλ
  have hPacket':packet≤∑owner∈O,M owner:=hPacket
  have hh:λ*packet≤b*(∑owner∈O,M owner):=
    (mul_le_mul_of_nonneg_left hPacket' hlam).trans (mul_le_mul_of_nonneg_right hλ' hsumM)
  change Real.exp (λ*packet)*_≤Real.exp (-a*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ)))
  calc
    _≤Real.exp (λ*packet)*(Real.exp (-a*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ)))*
        Real.exp (-b*(∑owner∈O,M owner))):=mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
    _=Real.exp (-a*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ)))*Real.exp (λ*packet-b*(∑owner∈O,M owner)):=by
      rw [show λ*packet-b*(∑owner∈O,M owner)=λ*packet+(-b*(∑owner∈O,M owner)) by ring,
        Real.exp_add]
      ring
    _≤Real.exp (-a*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ)))*1:=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hh)) (Real.exp_nonneg _)
    _=_:=by ring

theorem actualFirstGammaGuardedMandatoryMagnitudeReserve432
    (O:Finset (originalFullSeedComponent851 G.sites G.r))(hr:0≤G.r)(β:ℂ)(hβ:0≤β.re)(c t μ λ packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤λ)(hλ:λ≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner∈O,0<nativeOwnerCount G.sites G.r owner)
    
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:Z)
    (hPacket:actualFirstGammaMandatoryLive432 G V O β z→packet≤∑ owner∈O,M owner)
    (hNum:actualFirstGammaMandatoryLive432 G V O β z→∀owner∈O,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀live:actualFirstGammaMandatoryLive432 G V O β z,∀owner (ho:owner∈O),c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
      (hNum live owner ho).E-(hNum live owner ho).L):
    Real.exp (λ*packet)*
      ‖∏owner∈O,
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-(β.re*c*t^2/2)*(∑ owner∈O,(nativeOwnerCount G.sites G.r owner:ℝ))) :=by
  classical
  by_cases live:actualFirstGammaMandatoryLive432 G V O β z
  · exact actualFirstGammaMandatoryMagnitudeReserve432 G V O hr β hβ c t μ λ packet ht hμ
      hlam hλ M hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
  · have hz:(∏ o∈O,P β z o)=0:=by
      exact not_not.mp live
    rw [hz,norm_zero,mul_zero]
    positivity

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFirstGammaMandatoryMagnitudeReserve432
