import OriginalActualGeneratedComponentIntegrated851
import ActualOldOriginalFullIncidentScalarRealPrice432

/-! Exact original selected reverse group scalar weight (no Wick
coefficient in this weight). The owner product uses its literal
native generated physical roles, including actual moving-U H1
likelihood in V.likelihood. Use one true Used density; no
independent howner/hWeight or per-output normalization.
The true V source is constructed with the actual reverse
likelihood certificate; all remaining physical rate/rare
receipts stay named. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851
  ActualSeedOwnerCardinality851 NativeSchwartz
open Matrix MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
local instance (sites:Seed→Finset Y)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

def actualOldReverseGeneratedGroupScalarWeight432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ):(ι→ℝ)→ℂ:=
  originalFullSelectedActualPayload851 G.sites G.r G.kind G.anchors
    (actualMandatoryValue G V β) G.frozen (actualFrozenValue V) ratio base score

/-- Actual geometry and values generate the whole scalar payload
from its literal owner queries, the same one per-owner numerical
source, and the actual selected ratio/base/score, before the
common per-basis positive one-cs bank is contracted. -/
theorem actualOldReverseGeneratedGroupScalarPrice432
    (hr:0≤G.r)(hdiam:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfrozen:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (β:ℂ)(hβ:0<β.re)(c t:ℝ)(hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (hNum:∀owner:originalFullSeedComponent851 G.sites G.r,∀z,
      GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
        (V.rows z) G.w G.selected (V.cur z) (V.mean z) β
        G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
        (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)
    (F0:γ→(ι→ℝ)→ℝ)(P0:(ι→ℝ)→ℝ)(B0:ℝ)
    (hF0:∀g z,0≤F0 g z)(hB0:0≤B0)
    (hratio:∀g z,‖ratio g z‖≤F0 g z)(hbase:∀z,‖base z‖≤B0)
    (hscore:∀z,‖score z‖≤P0 z)
    (e:κ×χ↪ι)(R:ℝ)
    (hrare:∀z,¬(∀j:κ,R^2≤∑a:χ,(z (e (j,a)))^2)→base z=0)
    (Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)
    {Kc Dc ac Sc:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)
    (ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))
    (hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤Sc)(hmP:Measurable P0)
    (hP:∀z,0≤P0 z∧P0 z≤Sc*(1+∑i,(z i)^2)^k)
    (hf:Measurable (actualOldReverseGeneratedGroupScalarWeight432 G V β ratio base score)):
    let f:=actualOldReverseGeneratedGroupScalarWeight432 G V β ratio base score
    let ownerPrice:=fun owner:originalFullSeedComponent851 G.sites G.r=>
      Real.exp (-β.re*c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)/2)
    let B:=(∏owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),ownerPrice owner)*B0
    let price:=ENNReal.ofReal B*
      (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
      (ENNReal.ofReal (Sc^2*((2*k).factorial:ℝ)*
        (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    let R0:ℝ:=(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price).toReal
    Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖)∧
      (∫z,‖f z‖*‖actualComplexDensity Q β z‖)≤R0:=by
  classical
  intro f ownerPrice B price R0
  have howner:∀owner z,‖(∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors owner,
      actualMandatoryValue G V β l z)*(∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite owner,
      actualFrozenValue V l z)‖≤ownerPrice owner:=by
    intro owner z
    exact (hNum owner z).bound hr hβ.le hw hsum (hNoInner owner)
  exact actualOldOriginalFullIncidentScalarRealPrice432 G.sites G.r hr G.kind G.anchors hdiam
    (actualMandatoryValue G V β) G.frozen G.fsite (actualFrozenValue V) hfrozen
    ratio base score ownerPrice F0 P0 B0 (fun _=>Real.exp_nonneg _) hF0 hB0
    howner hratio hbase hscore e R hrare Q C0 hQ β hβ hK hC hcap ha has d x hd hx hD hsmall
    hmF hFbound k hS hmP hP hf

end
end XuGap.ActualGeneratedComponentIntegrated851
