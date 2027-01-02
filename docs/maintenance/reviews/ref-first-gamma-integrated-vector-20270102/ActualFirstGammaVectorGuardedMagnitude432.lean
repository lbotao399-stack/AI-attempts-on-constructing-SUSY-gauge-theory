import ActualFullSelectedVectorGuardedMagnitude432
import ActualFirstGammaGuardedOwnerSubset432
import OriginalActualWickAllOutputBound851
import OriginalActualFullSelectedGuardedMagnitudeReserve851
import OriginalActualFullSelectedFlagReserve851
import Mathlib.Tactic

/-! Actual component-local selected payload on the ORIGINAL global
geometry; only the genuine local B roster is restricted. One all-
output Wick norm and one actual packet tilt. Source candidate. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851 ActualWickGeneratedBase851 ActualWickPhysicalKey851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
variable (BΓ:Finset(originalFullSeedComponent851 G.sites G.r))

def actualFirstGammaPayload432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):ℂ:=
  (∏owner∈BΓ,actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z))*
     (∏g,ratio g z)*actualClippedWickValue W (fun z=>∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2) z*score z

def actualFirstGammaVectorLive432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):Prop:=
  ∃o:Finset Out,actualFirstGammaPayload432 G V {W with out:=o} BΓ β ratio score e R z≠0

theorem actualFirstGammaVectorMandatoryLive432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ)
    (live:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z):
    actualFirstGammaMandatoryLive432 G V BΓ β z:=by
  obtain ⟨o,ho⟩:=live
  intro hz
  apply ho
  unfold actualFirstGammaPayload432
  rw [hz,zero_mul,zero_mul,zero_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem actualFirstGammaVectorGuardedMagnitude432
    (hr:0≤G.r)
    (β:ℂ)(hβ:0≤β.re)(c t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner∈BΓ,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:ι→ℝ)
    (ratio:γ→(ι→ℝ)→ℂ)(score: (ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)
    (hPacket:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→
      packet≤∑ owner∈BΓ,M owner)
    (hNum:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→∀owner∈BΓ,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀live:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z,∀owner (hmem:owner∈BΓ),
      c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
      (hNum live owner hmem).E-(hNum live owner hmem).L)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0:ℝ)(hP0:0≤P0)
    (hratio:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→‖score z‖≤P0)
    (wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→∀i p,‖W.openCoeff z i p‖≤wo i p)
    (hp:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→∀i j p,‖W.pairCoeff z i j p‖≤wp i j p)
    (hopen:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→∀i,∑p,wo i p≤s)
    (hpair:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→∀i,∑j,∑p,wp i j p≤b)
    (hscalar:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z→‖W.scalar z‖≤scalarCap):
    Real.exp (lam*packet)*(∑out:Finset Out,‖actualFirstGammaPayload432 G V {W with out:=out} BΓ β ratio score e R z‖)≤
      Real.exp (-(β.re*c*t^2/2)*(∑ owner∈BΓ,(nativeOwnerCount G.sites G.r owner:ℝ)))*(∏g,F0 g)*
        (scalarCap*(s+2*(Real.sqrt b/W.h))^n)*P0:=by
  classical
  have hfprod:0≤∏g,F0 g:=Finset.prod_nonneg (fun g _=>hF0 g)
  by_cases live:actualFirstGammaVectorLive432 G V W BΓ β ratio score e R z
  · have hown:=actualFirstGammaMandatoryMagnitudeReserve432 G V BΓ hr β hβ c t μ lam packet ht hμ hlam hλ
      M hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
    have hrat : ‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    let rare:=fun z:ι→ℝ=>∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2
    have hw0:=actualClippedWickAllTargetsBound W rare z wo wp s b scalarCap hh hb hs hs0
      (ho live) (hp live) (hopen live) (hpair live) (hscalar live)
    have hsc:=hscore live
    unfold actualFirstGammaPayload432
    simp only [norm_mul]
    -- Factor scalar mandatory, ratio, and score ONCE outside the
    -- literal all-output Wick sum, before the common integral.
    calc
      _=(Real.exp (lam*packet)*
      ‖∏owner∈BΓ,actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖)*‖∏g,ratio g z‖*
         (∑out:Finset Out,‖actualClippedWickValue {W with out:=out} rare z‖)*‖score z‖:=by
        simp only [norm_mul,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro out _
        dsimp [rare]
        ring
      _≤_:=by gcongr
  · have hpay:∀out:Finset Out,actualFirstGammaPayload432 G V {W with out:=out} BΓ β ratio score e R z=0:=by
      intro out
      by_contra hn
      exact live ⟨out,hn⟩
    simp [hpay]
    positivity

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFirstGammaVectorGuardedMagnitude432
