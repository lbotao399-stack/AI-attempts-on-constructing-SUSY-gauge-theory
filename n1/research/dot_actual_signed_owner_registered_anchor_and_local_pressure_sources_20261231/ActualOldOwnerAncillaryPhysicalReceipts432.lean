import ActualOldOwnerAncillaryPhysicalValues432
import ActualOldOwnerAncillaryScalarConstants432

/-! Complete actual physical ancillary NUMERICAL receipts at one
old selected held chart. Plug these into U13's literal reverse
GeneratedOwnerNumerics constructor with unchanged actual E/L and
likelihood. Every hsg,hdet,hfactor,hF,hD,hAbsorb now refers to
the same literal physical keys. Original actual A/Ahat spectral
bands, profile bounds and fixed scale choices are explicit. 
Source-only. -/
noncomputable section
namespace XuGap
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
  ActualGeneratedAncillaryQueryCounts851 ActualSeedOwnerCardinality851
  ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01
  NativeSchwartz Step17Source.Occupied.Marked
  ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K:Type}[Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable {TagA TagB:Type*}[Fintype TagA][Fintype TagB]

theorem actualOldOwnerAncillaryPhysicalReceipts432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)
    (hb:500*r≤(b:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (frozen:Finset (Link n))
    (X Xref:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
    (covered bad:Site n→Bool)(active:Link n→Bool)(rlink:Link n→ℝ)
    (hχ:∀v,0≤χ v∧χ v≤1)(hρ:∀v,0≤rho v∧rho v≤1)
    (A Aflat:Matrix (Link n×Fin 3) (Link n×Fin 3) ℝ)
    (O Oflat:NativeWindowRoster (Link n×Fin 3))
    (m0 M0:ℝ)(hm0:0<m0)(hM0:m0≤M0)(hA:A.PosDef)(hAf:Aflat.PosDef)
    (hl:(A-m0•(1:Matrix (Link n×Fin 3) (Link n×Fin 3) ℝ)).PosSemidef)
    (hu:(M0•(1:Matrix (Link n×Fin 3) (Link n×Fin 3) ℝ)-A).PosSemidef)
    (hlf:(Aflat-m0•(1:Matrix (Link n×Fin 3) (Link n×Fin 3) ℝ)).PosSemidef)
    (huf:(M0•(1:Matrix (Link n×Fin 3) (Link n×Fin 3) ℝ)-Aflat).PosSemidef)
    (j0 g:ℝ)(hj:0<j0)(hg:0<g)(hg1:g≤1)(β:ℂ)(hβ:β≠0)(hβcap:‖β‖≤3/g^2)
    (x B0 S c cS:ℝ)(hx:1≤x)(hlog:x=Real.log (1/g))
    (hB:0≤B0)(hBcap:(b:ℝ)≤B0*x^2)(ht:X.t=g*S)
    (hRe:(1/2:ℝ)≤β.re*g^2)(hc:0<c)(hcS:0<cS)(hslow:20≤Real.log x)
    (hSize:let H0:ℝ:=(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)
      let F0:=4*(L:ℝ)^4*Ninc*(2*B0+1)^4
      let T0:=5*(Ninc:ℝ)*(2*B0+1)^4
      4*(actualOldOwnerComplexChartG0_432 j0*F0+actualOldOwnerPairedLogP432 m0 M0*F0+
        H0*T0)/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤S):
    let G:=actualOldOwnerComplexChartG432 j0 g
    let P:=actualOldOwnerPairedLogP432 m0 M0
    let H0:ℝ:=(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)
    let Bf:=actualOldOwnerAuxPhysicalCount432 L b Ninc
    let Bd:=actualOldOwnerAuxPhysicalCount432 L b Ninc
    let Bt:=actualOldOwnerAuxTagCount432 b Ninc
    let sg:=actualOwnerComplexChartSg432 j0 β
    let detLog:=fun e:Link n=>
      ((-actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.localPair e):ℝ):ℂ)
    let profile:=actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink
    0≤G ∧ 0≤P ∧ ‖sg⁻¹‖≤Real.exp G ∧
    (∀d∈generatedDetRows sites r C0 (actualOldDetPhysicalAnchors432 (m:=m) L),(detLog d).re≤P) ∧
    (∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432 Xref L covered active),‖profile l‖≤1) ∧
    ((generatedFrozenRows sites r C0 frozen (fun e=>nativeCenteredParent (m:=m) L e.1)).card:ℝ)≤
      Bf*(nativeOwnerCount sites r C0:ℝ) ∧
    ((generatedDetRows sites r C0 (actualOldDetPhysicalAnchors432 (m:=m) L)).card:ℝ)≤
      Bd*(nativeOwnerCount sites r C0:ℝ) ∧
    G*Bf+P*Bd+H0*Bt≤β.re*c*X.t^2/2:=by
  dsimp only
  obtain ⟨hG,hG0,hGcap⟩:=actualOldOwnerComplexGLinear432 j0 g x hg hx hlog
  have hP:0≤actualOldOwnerPairedLogP432 m0 M0:=by unfold actualOldOwnerPairedLogP432; positivity
  obtain ⟨hF,hD⟩:=actualOldOwnerPhysicalAuxCounts432 sites r hr C0 b Ninc L hL hn hb hi frozen
  refine ⟨hG,hP,actualOwnerComplexChartSgBound432 j0 g hj hg hg1 β hβ hβcap,?_,?_,hF,hD,?_⟩
  · intro d _
    exact actualOwnerPhysicalPairedLogFromSpectral432 A Aflat O Oflat d m0 M0 hm0 hM0 hA hAf hl hu hlf huf
  · intro l _
    exact actualOldOwnerProfileBound432 X χ rho δ W cchart Sf Sn covered bad active rlink hχ hρ l
  · exact actualOldOwnerPhysicalAuxAbsorb432 L b Ninc x B0
      (actualOldOwnerComplexChartG432 j0 g) (actualOldOwnerPairedLogP432 m0 M0)
      ((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)) (actualOldOwnerComplexChartG0_432 j0)
      g X.t S β.re c cS hx hB hBcap hG hP (by positivity) hG0 hGcap hg ht hRe hc hcS hslow hSize hS

end XuGap
#print axioms XuGap.actualOldOwnerAncillaryPhysicalReceipts432
