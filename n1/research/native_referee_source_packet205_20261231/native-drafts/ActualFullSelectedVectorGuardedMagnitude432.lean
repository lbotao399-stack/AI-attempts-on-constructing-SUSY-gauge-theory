import ActualGeneratedSelectedFullVector432
import OriginalActualWickAllOutputBound851
import OriginalActualFullSelectedGuardedMagnitudeReserve851
import OriginalActualFullSelectedFlagReserve851
import Mathlib.Tactic

/-! Actual complete selected magnitude-tilted physical payload. The
same held owner and packet magnitude is spent before the common
ratio/rare/Wick/score integral; seed-count decay is retained.
Source only: actual physical owner/packet coverage and E-L are named.
Critical original (11.5) scope: actual suppliers only when FULL literal
selected payload is nonzero, including optional chart protectors. -/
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
/-- Actual all-output Wick bound, by one literal path roster and
compiled all-target canonical word estimate. Restrict physical target
bank using actual injection; never multiply by #output subsets. -/
theorem actualClippedWickAllTargetsBound {Z:Type}
    (W0:ActualWickValues (Z:=Z)(Out:=Out)(O:=O)(PT:=PT))
    (rare:Z→Prop)(z:Z)(wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)
    (s b scalarCap:ℝ)(hh:0<W0.h)(hb:0<b)(hs:0≤scalarCap)(hS:0≤s)
    (ho:∀i p,‖W0.openCoeff z i p‖≤wo i p)(hp:∀i j p,‖W0.pairCoeff z i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (hscalar:‖W0.scalar z‖≤scalarCap):
    (∑out:Finset Out,‖actualClippedWickValue {W0 with out:=out} rare z‖)
      ≤scalarCap*(s+2*(Real.sqrt b/W0.h))^n:=by
  classical
  by_cases he:rare z
  · simp only [actualClippedWickValue,if_pos he,norm_mul]
    rw [←Finset.mul_sum]
    exact mul_le_mul hscalar
      (actualOriginalFiniteBaseAllTargetsBound (W0.openCoeff z)
        (fun i j=>W0.pairCoeff z i (W0.key j)) W0.target wo
        (fun i j=>wp i (W0.key j)) W0.h b s hh hb ho (fun i j p=>hp i (W0.key j) p) hopen
        (fun i=>(actualFullTargetRestrictedSum W0.key wp
          (fun i j p=>(norm_nonneg _).trans (hp i j p)) i).trans (hpair i)))
      (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) hs
  · simp [actualClippedWickValue,he]
    positivity

/-- Full literal generated vector live on at least ONE target. All
chart/owner/ratio/score/row suppliers do not depend on which target
coefficient is read. The whole vector zero branch is handled first. -/
def actualSelectedVectorLive (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):Prop:=
  ∃out:Finset Out,actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z≠0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem actualFullSelectedVectorGuardedChartMagnitudeReserve
    (hr:0≤G.r)(hdia:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfroz:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (β:ℂ)(hβ:0≤β.re)(c t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:ι→ℝ)
    (ratio:γ→(ι→ℝ)→ℂ)(score: (ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)
    (hPacket:actualSelectedVectorLive G V W β ratio score e R z→
      letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),M owner)
    (hNum:actualSelectedVectorLive G V W β ratio score e R z→∀owner,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀live:actualSelectedVectorLive G V W β ratio score e R z,∀owner,
      c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
      (hNum live owner).E-(hNum live owner).L)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0:ℝ)(hP0:0≤P0)
    (hratio:actualSelectedVectorLive G V W β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualSelectedVectorLive G V W β ratio score e R z→‖score z‖≤P0)
    (wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:actualSelectedVectorLive G V W β ratio score e R z→∀i p,‖W.openCoeff z i p‖≤wo i p)
    (hp:actualSelectedVectorLive G V W β ratio score e R z→∀i j p,‖W.pairCoeff z i j p‖≤wp i j p)
    (hopen:actualSelectedVectorLive G V W β ratio score e R z→∀i,∑p,wo i p≤s)
    (hpair:actualSelectedVectorLive G V W β ratio score e R z→∀i,∑j,∑p,wp i j p≤b)
    (hscalar:actualSelectedVectorLive G V W β ratio score e R z→‖W.scalar z‖≤scalarCap):
    Real.exp (lam*packet)*(∑out:Finset Out,‖actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z‖)≤
      Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*(∏g,F0 g)*
        (scalarCap*(s+2*(Real.sqrt b/W.h))^n)*P0:=by
  classical
  have hfprod:0≤∏g,F0 g:=Finset.prod_nonneg (fun g _=>hF0 g)
  by_cases live:actualSelectedVectorLive G V W β ratio score e R z
  · have hown:=actualFullMandatoryMagnitudeReserve G V hr β hβ c t μ lam packet ht hμ hlam hλ
      M hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
    have hown':Real.exp (lam*packet)*
      ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
         (∏l∈G.frozen,actualFrozenValue V l z)‖≤
      Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ)):=by
      rw [←originalFullMandatoryGeneratorProduct851 G.sites G.r hr G.kind G.anchors hdia (fun l=>actualMandatoryValue G V β l z),
          ←originalFullFrozenGeneratorProduct851 G.sites G.r G.frozen G.fsite hfroz (fun l=>actualFrozenValue V l z),
          ←Finset.prod_mul_distrib]
      exact hown
    have hrat : ‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    let rare:=fun z:ι→ℝ=>∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2
    have hw0:=actualClippedWickAllTargetsBound W rare z wo wp s b scalarCap hh hb hs hs0
      (ho live) (hp live) (hopen live) (hpair live) (hscalar live)
    have hsc:=hscore live
    unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
    simp only [norm_mul]
    -- Factor scalar mandatory, ratio, and score ONCE outside the
    -- literal all-output Wick sum, before the common integral.
    calc
      _=(Real.exp (lam*packet)*
      ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
         (∏l∈G.frozen,actualFrozenValue V l z)‖)*‖∏g,ratio g z‖*
         (∑out:Finset Out,‖actualClippedWickValue {W with out:=out} rare z‖)*‖score z‖:=by
        simp only [norm_mul,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro out _
        dsimp [rare]
        ring
      _≤_:=by gcongr
  · have hpay:∀out:Finset Out,actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z=0:=by
      intro out
      by_contra hn
      exact live ⟨out,hn⟩
    simp [hpay]
    positivity

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualClippedWickAllTargetsBound
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullSelectedVectorGuardedChartMagnitudeReserve
