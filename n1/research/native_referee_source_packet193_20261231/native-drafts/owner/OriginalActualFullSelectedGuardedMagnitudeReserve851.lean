import OriginalActualFullMandatoryMagnitudeReserve851
import OriginalActualFullSelectedFlagReserve851
import Mathlib.Tactic

/-! Actual complete selected magnitude-tilted physical payload. The
same held owner and packet magnitude is spent before the common
ratio/rare/Wick/score integral; seed-count decay is retained.
Source only: actual physical owner/packet coverage and E-L are named.
Critical original (11.5) scope: owner numerics only when literal
mandatory profile/test product is nonzero. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
/-- The literal product on which original (11.5) is allowed to use
the physical owner estimate. If any required profile/test vanishes,
this full physical product is zero before the Gaussian bound. -/
def actualMandatoryLive (β:ℂ)(z:ι→ℝ):Prop:=
    (∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
      (∏l∈G.frozen,actualFrozenValue V l z)≠0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem actualFullSelectedGuardedMagnitudeReserve
    (hr:0≤G.r)(hdia:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfroz:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (β:ℂ)(hβ:0≤β.re)(c t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:ι→ℝ)
    (hPacket:actualMandatoryLive G V β z→
      letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),M owner)
    (hNum:actualMandatoryLive G V β z→∀owner,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀live:actualMandatoryLive G V β z,∀owner,
      c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
      (hNum live owner).E-(hNum live owner).L)
    (ratio:γ→(ι→ℝ)→ℂ)(score: (ι→ℝ)→ℂ)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0:ℝ)(hratio:∀g,‖ratio g z‖≤F0 g)(hscore:‖score z‖≤P0)
    (e:κ×χ↪ι)(R:ℝ)
    (wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:∀i p,‖W.openCoeff z i p‖≤wo i p)(hp:∀i j p,‖W.pairCoeff z i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (hscalar:‖W.scalar z‖≤scalarCap):
    Real.exp (lam*packet)*‖actualGeneratedSelectedPayload G V W β ratio score e R z‖≤
      Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*(∏g,F0 g)*
        (scalarCap*(s+2*(Real.sqrt b/W.h))^n)*P0:=by
  classical
  have hown':Real.exp (lam*packet)*
    ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
       (∏l∈G.frozen,actualFrozenValue V l z)‖≤
    Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ)):=by
    by_cases live:actualMandatoryLive G V β z
    · have hown:=actualFullMandatoryMagnitudeReserve G V hr β hβ c t μ lam packet ht hμ hlam hλ
        M hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
      rw [←originalFullMandatoryGeneratorProduct851 G.sites G.r hr G.kind G.anchors hdia (fun l=>actualMandatoryValue G V β l z),
          ←originalFullFrozenGeneratorProduct851 G.sites G.r G.frozen G.fsite hfroz (fun l=>actualFrozenValue V l z),
          ←Finset.prod_mul_distrib]
      exact hown
    · have hz:(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
        (∏l∈G.frozen,actualFrozenValue V l z)=0 := by
          unfold actualMandatoryLive at live
          exact not_not.mp live
      rw [hz,norm_zero,mul_zero]
      positivity
  have hrat : ‖∏g,ratio g z‖≤∏g,F0 g:=by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio g)
  have hfprod:0≤∏g,F0 g:=Finset.prod_nonneg (fun g _=>hF0 g)
  have hp0:0≤P0:=(norm_nonneg _).trans hscore
  let rare:=fun z:ι→ℝ=>∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2
  have hw0:=actualClippedWickBound W rare z wo wp s b scalarCap hh hb hs hs0 ho hp hopen hpair hscalar
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _=(Real.exp (lam*packet)*
    ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
       (∏l∈G.frozen,actualFrozenValue V l z)‖)*‖∏g,ratio g z‖*
       ‖actualClippedWickValue W rare z‖*‖score z‖:=by dsimp [rare]; ring
    _≤_:=by gcongr
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullSelectedGuardedMagnitudeReserve
