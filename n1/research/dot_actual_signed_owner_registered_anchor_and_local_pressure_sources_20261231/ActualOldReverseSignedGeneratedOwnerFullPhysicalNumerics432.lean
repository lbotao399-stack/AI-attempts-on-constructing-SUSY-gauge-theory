import ActualOldReverseOwnerNumericsWithPhysicalLikelihood432
import ActualOldReverseSignedChartOwnerGeometry432
import ActualOldReversePhysicalFrozenRoster432
import ActualOldOwnerAncillaryPhysicalReceipts432

/-! Corrected signed chart actual old reverse numerical owner certificate:
the same actual physical G, V from the current selected source,
true frozen mask, actual moving-U H1 likelihood, exact original
paired-log / sg / profile ancillary receipts, and the actual
same-row inner/annular energy certificate. No independent
howner, hNum, likelihood or determinant price in the selected
group consumer. The genuine corrected physical energy and
spectral/row source remains required; native replay separate. -/
namespace XuGap
open ActualOldReversePhysicalOwnerGeometryValues432
  ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
  ActualGeneratedOwnerData851 ActualGeneratedComponentIntegrated851
  ActualGeneratedAncillaryQueryCounts851 ActualSeedOwnerCardinality851
  ActualOwnerEnergyBinding851 ActualOwnerNativeAnchorAffineBind851
  ActualSixPhysicalRows851 ActualInnerUnionReserve851 ActualSelectedEnergyRoster851
  ActualCompulsoryOwnerFinal851
  ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01
  NativeSchwartz Step17Source.Occupied.Marked ActualPhysicalWindowResidual851
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
variable {Seed F B C K:Type}[Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable {Z S:Type*}{TagA TagB Box:Type*}[Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box]
variable (Xref:H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
local notation "h0" => actualFirstIdentityChannel432
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(L:ℕ)(tree:Link N.val→Bool)
variable (potF:H→F→Finset (Link N.val))(potB:H→B→Finset (Link N.val))
variable (complChart:H→K→Site M.val)(w:H→ℝ)
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
variable (X:Z→H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (affF meanF:Z→H→F→Fin 2→Fin 3→ℝ)
variable (affB meanB:Z→H→B→Fin 3→ℝ)
variable (j0:ℝ)(β:ℂ)
variable (A Aflat:Z→Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (O Oflat:Z→NativeWindowRoster (Link N.val×Fin 3))
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
variable (bad:Z→Site N.val→Bool)(rlink:Z→Link N.val→ℝ)
variable (JN:ℕ)
variable (siteOK:S→Config N.val→Site M.val→Prop)(eligible:S→Config N.val→Site M.val→TagA→Prop)
variable (bondOK:S→Config N.val→(Site M.val→TagA)→Link M.val→Prop)
variable (decode:Link M.val→(Fin JN→Box)→TagB)
variable (x:Z→S)(U:Z→Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Frozen" => actualOldReverseFrozenRoster432 sites r L tree
local notation "Geo" => actualOldReverseSignedChartOwnerGeometry432 Xref cutF cutC sites r L tree potF potB
  complChart w Frozen (fun e=>nativeCenteredParent (m:=M.val) L e.1)
    (actualOldDetPhysicalAnchors432 (m:=M.val) L) anchorsTag
    (actualOldOwnerProfileAnchors432 (Xref h0) L covered active) actualOldOwnerProfileKind432
local notation "Val" => actualOldOwnerAncillaryValues432 X h0 w affF meanF affB meanB
  j0 β A Aflat O Oflat χ rho δ W cchart Sf Sn covered bad active rlink
  JN siteOK eligible bondOK decode x U a b

/-- One actual selected owner at held z; use the same physical
geometry and values as the final scalar/one-cs read. The actual
energy result can be the ordinary reserve or the strengthened
packet-magnitude reserve, retaining the exact E and Loss. -/
def actualOldReverseSignedGeneratedOwnerFullPhysicalNumerics432
    (z:Z)(C0:originalFullSeedComponent851 sites r)(hr:1≤r)
    (bRad Ninc:ℕ)(hL:0<L)(hn:N.val=L*M.val)(hb:500*r≤(bRad:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (hAnch:∀l,anchorsTag l⊆actualOldReverseLikelihoodAnchors432 l)
    (hne:∀p,¬siteOK (x z) (U z) p→∃i,eligible (x z) (U z) p i)
    (hχ:∀v,0≤χ v∧χ v≤1)(hρ:∀v,0≤rho v∧rho v≤1)
    (m0 M0:ℝ)(hm0:0<m0)(hM0:m0≤M0)(hA:(A z).PosDef)(hAf:(Aflat z).PosDef)
    (hl:(A z-m0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hu:(M0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)-A z).PosSemidef)
    (hlf:(Aflat z-m0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (huf:(M0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)-Aflat z).PosSemidef)
    (g:ℝ)(hj:0<j0)(hg:0<g)(hg1:g≤1)(hβ:β≠0)(hβcap:‖β‖≤3/g^2)
    (xlog B0 Sval c cS E Loss:ℝ)(hx:1≤xlog)(hlog:xlog=Real.log (1/g))
    (hB:0≤B0)(hBcap:(bRad:ℝ)≤B0*xlog^2)(ht:(X z h0).t=g*Sval)
    (hRe:(1/2:ℝ)≤β.re*g^2)(hc:0<c)(hcS:0<cS)(hslow:20≤Real.log xlog)
    (hSize:let H0:ℝ:=(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)
      let F0:=4*(L:ℝ)^4*Ninc*(2*B0+1)^4
      let T0:=5*(Ninc:ℝ)*(2*B0+1)^4
      4*(actualOldOwnerComplexChartG0_432 j0*F0+actualOldOwnerPairedLogP432 m0 M0*F0+
        H0*T0)/(c*cS^2)≤xlog)
    (hS:cS*Real.exp ((Real.log xlog)^2/4)≤Sval)
    (hw:∀h,0≤w h)(hsum:∑h,w h=1)
    (hEnergy:
      (∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r C0)
        ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h)) ∧
      (-Loss≤∑h,(w h*rawOwnedEnergy
        (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
        ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h)+
        negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
          ((Geo).affine h) ((Geo).selected h) ((Val).cur z h))) ∧
      c*(X z h0).t^2*(nativeOwnerCount sites r C0:ℝ)≤E-Loss)
    (cap:ℝ)(hcap:2*r≤10*r-cap)
    (hFpot:∀h p e,e∈potF h p→dist ((Geo).fine h p) (nativeCenteredParent (m:=M.val) L e.1)≤cap)
    (hBpot:∀h p e,e∈potB h p→dist ((Geo).noise h p) (nativeCenteredParent (m:=M.val) L e.1)≤cap):
    GeneratedOwnerNumerics sites r C0 (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
      ((Val).rows z) w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
      ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
      ((Val).detLog z) ((Val).likelihood z) ((Val).profile z) c (X z h0).t:=by
  classical
  have ha:=actualOldOwnerAncillaryPhysicalReceipts432 (TagA:=TagA)(TagB:=TagB)
    sites r hr C0 bRad Ninc L hL hn hb hi Frozen (X z h0) (Xref h0)
    χ rho δ W cchart Sf Sn covered (bad z) active (rlink z) hχ hρ
    (A z) (Aflat z) (O z) (Oflat z) m0 M0 hm0 hM0 hA hAf hl hu hlf huf
    j0 g hj hg hg1 β hβ hβcap xlog B0 Sval c cS hx hlog hB hBcap ht hRe hc hcS hslow hSize hS
  obtain ⟨hG,hP,hsg,hdet,hprofile,hFrozen,hDet,hAbsorb⟩:=ha
  have hReβ:0≤β.re:=by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg g)]
  have hNoInner:∀h p,actualInnerUnionMask sites r C0 ((Geo).affine h p)=true→(Geo).selected h p=false:=by
    intro h p hp
    exact actualOldReverseSignedChartNoInner432 Xref cutF cutC sites r cap L hcap tree potF potB
      complChart w Frozen (Geo).fsite (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
      hFpot hBpot C0 h p hp
  exact actualOldReverseGeneratedOwnerNumericsWithPhysicalLikelihood432 JN sites r hr C0 bRad Ninc hb hi
    anchorsTag hAnch siteOK eligible bondOK decode (x z) (U z) a b hne
    (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
    ((Val).rows z) w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite ((Val).sg z)
    (Geo).anchorsDe (Geo).anchorsPr (Geo).kindPr ((Val).detLog z) ((Val).profile z)
    c (X z h0).t E Loss (actualOldOwnerComplexChartG432 j0 g)
    (actualOldOwnerPairedLogP432 m0 M0)
    (actualOldOwnerAuxPhysicalCount432 L bRad Ninc)
    (actualOldOwnerAuxPhysicalCount432 L bRad Ninc)
    hReβ hw hsum hNoInner hEnergy.1 hEnergy.2.1 hEnergy.2.2
    hG hP hsg hdet hprofile hFrozen hDet hAbsorb

end
end XuGap
