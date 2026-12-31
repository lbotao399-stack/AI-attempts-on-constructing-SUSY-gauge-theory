import ActualOldReverseHeldTaggedGammaMagnitudeScalarPrice432
import B7ActualOldComponentExplicitUsedMarginal432

/-! Direct actual Gamma one-Used physical scalar magnitude receiver.
The Used coordinates are no longer an arbitrary supplied Finset:
construct them from the actual native midpoint windows and literal
complete raw + explicit Z union before defining the held chart.
Thus this scalar receiver and B1 one-cs integration use the same
actual precision and same coordinate type by reduction. Actual complete
Sraw/Zreads label population and weight callback remain original receipts. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualGeneratedOwnerData851 ActualGeneratedComponentIntegrated851
  ActualGeneratedSeedGeometry851 ActualSeedOwnerCardinality851 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualFiniteSU2OverlapU01 ActualInnerUnionReserve851
  ActualOwnerEnergyBinding851 ActualSelectedEnergyRoster851 ActualCompulsoryOwnerFinal851
  ActualGeneratedOwnerModulus851 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
  ActualGeneratedAffineMask851 ActualOwnerNativeAnchorAffineBind851
  ActualOldReverseRawTaggedPredictor432
  ActualOldReversePhysicalOwnerGeometryValues432 ActualPredictorTrueMean851 NativeSchwartz
open ActualChosenSeedSector851 ActualInnerOwnerRefinement851 ActualInnerUnionMagnitude851
  ActualOwnerAllFlaggedMagnitude851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "h0" => actualFirstIdentityChannel432
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (cutC:Paper.Lattice M)
variable (cut:ℕ)(r:ℝ)(tree:Link N.val→Bool)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "Ref" => actualOldAllChannelCopiedInputTotal432 T steps row v V cutC cut
local notation "Xref" => Ref h0
local notation "sites" => generatedSeedSites Xref step.L (fun x=>x) Sf Sn Bad
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)
local notation "NativeWindows" => actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "used" => actualOldComponentCoordinates432 NativeWindows Sraw Zreads
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC cut
  sites r tree UF dchart cfrozen χfrozen
local notation "Held" => actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  Rows0 used UF unused y hy cutF
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)
local notation "Geo" => actualOldReverseHeldTrueOwnerGeometryTotal432 T steps row v cutC cut sites r tree anchorsTag covered
local notation "Frozen" => actualOldReverseFrozenRoster432 sites r step.L tree
local notation "Active" => actualActiveLink sites step.L r tree
local notation "Amat" => fullSelectedGram (Held).w (Held).rows
local notation "Windows0" => actualOldReversePhysicalAllWindows432 (N:=N) step.L r
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (bad:(used→ℝ)→Site N.val→Bool)(rlink:(used→ℝ)→Link N.val→ℝ)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0" => (Fin 4→Fin step.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)
variable (decode:Link M.val→(Fin step.J→Box0)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "RawGeo" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "Moving" => actualOldReverseHeldTaggedMovingInput432 (RawGeo) (Held) a b hδ
  steps step row v V cutC cut
local notation "SiteOK" => (fun (_:Unit)=>rawSiteOK432 (RawGeo))
local notation "Eligible" => (fun (_:Unit)=>rawSiteEligible432 (RawGeo))
local notation "BondOK" => (fun (_:Unit)=>rawBondOK432 (RawGeo))
local notation "Val" => actualOldReverseHeldWeightedOwnerValues432 (Held) (Moving) j0 β Aflat
  step.L r χ rho δ W cchart Sf Sn covered bad Active rlink
  step.J SiteOK Eligible BondOK decode (fun _=>()) a b

open XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
local instance : DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable {Kg Optional E:Type}[DecidableEq Kg][DecidableEq Optional][Fintype E][DecidableEq E]
variable (mult:E→ℕ)(Kset:Finset Kg)(Oopt:Finset Optional)
local notation "Bset" => actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset Oopt
local notation "Key" => ActualSelectedGasKey Bank
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Read" => actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset Oopt cutF read0
variable (Γ:ActualPhysicalComponent N M step.L cutF Bank Read)
local notation "OwnersΓ" => actualOldGammaFullOwners432 sites r mult Kset Oopt step.L cutF read0 Γ
local notation "PΓ" P => actualOldGammaPhysicalPacket432 sites r mult Kset Oopt step.L cutF read0 Γ P


open MeasureTheory
open scoped ENNReal
variable {γ κ χ0:Type}[Fintype γ][Fintype κ][Fintype χ0]
local notation "Q" => actualHeldLocalPrecision (Held).w (Held).rows used y

theorem actualOldReverseHeldTaggedGammaComponentUnionMagnitudeScalarPrice432
    (hr:1≤r)(hBad:Bad=actualOutputBadSites Xref)
    (c μ λ:ℝ)(ht:0<v.t)(hμ:0≤μ)(hβ:0<β.re)(hλ0:0≤λ)(hλ:λ≤β.re*μ*v.t/2)
    (P:Finset C)
    (bankLive:∀z:used→ℝ,
      (∏owner∈OwnersΓ,actualOldReverseSelectedOwnerFactor432 (Geo) (Val) β owner z)≠0→
      ∀owner∈OwnersΓ,
      {n:GeneratedOwnerNumerics sites r owner (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
        ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
        ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
        ((Val).detLog z) ((Val).likelihood z) ((Val).profile z) c v.t //
        c*v.t^2*(nativeOwnerCount sites r owner:ℝ)+
        μ*v.t*ownedFlaggedMagnitude Xref (actualInnerUnionMask sites r owner) (fun f=>toNativeSite f.1)≤n.E-n.L})
    (cap:ℝ)(hcap:2*r≤10*r-cap)
    (hFpot:∀h p e,e∈actualOldOrdinaryPhysicalFinePotential432 cutF h cut p→
      dist ((Geo).fine h p) (nativeCenteredParent (m:=M.val) step.L e.1)≤cap)
    (hBpot:∀h p e,e∈T.physicalDQReads h p→
      dist ((Geo).noise h p) (nativeCenteredParent (m:=M.val) step.L e.1)≤cap)
    (ratio:γ→(used→ℝ)→ℂ)(base score:(used→ℝ)→ℂ)
    (F0:γ→(used→ℝ)→ℝ)(P0:(used→ℝ)→ℝ)(B0:ℝ)
    (hF0:∀g z,0≤F0 g z)(hB0:0≤B0)
    (hratio:∀g z,‖ratio g z‖≤F0 g z)(hbase:∀z,‖base z‖≤B0)
    (hscore:∀z,‖score z‖≤P0 z)
    (e:κ×χ0↪used)(R:ℝ)
    (hrare:∀z,¬(∀j:κ,R^2≤∑a:χ0,(z (e (j,a)))^2)→base z=0)
    (C0:Matrix used used ℝ)(hQ:(Q).PosDef)
    {Kc Dc ac Sc:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcapC:(Kc • (1:Matrix used used ℝ)-C0).PosSemidef)
    (ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→used→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))
    (hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤Sc)(hmP:Measurable P0)
    (hP:∀z,0≤P0 z∧P0 z≤Sc*(1+∑i,(z i)^2)^k)
    (hf:Measurable (actualOldReverseLocalOwnerScalarWeight432 (Geo) (Val) OwnersΓ β ratio base score)):
    let f:=actualOldReverseLocalOwnerScalarWeight432 (Geo) (Val) OwnersΓ β ratio base score
    let Bmass:=Real.exp (-(β.re*c*v.t^2/2)*
      (Fintype.card (ActualOldLocalSelectedSeed432 sites r OwnersΓ):ℝ))*B0
    let price:=ENNReal.ofReal Bmass*
      (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ0:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
      (ENNReal.ofReal (Sc^2*((2*k).factorial:ℝ)*
        (4*(1+Kc)*((Fintype.card used:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    let R0:ℝ:=(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card used:ℝ)/2))*price).toReal
    Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖)∧
      Real.exp (λ*flaggedMagnitude Xref (PΓ P))*(∫z,‖f z‖*‖actualComplexDensity Q β z‖)≤R0:=by
  exact actualOldReverseHeldTaggedGammaMagnitudeScalarPrice432 T steps row v cutC cut r tree
    Sf Sn Bad UF dchart cfrozen χfrozen used unused y hy anchorsTag covered j0 β Aflat
    χ rho δ W cchart bad rlink axialDecode member decode δF δQ Cn hδ a b
    mult Kset Oopt read0 Γ hr hBad c μ λ ht hμ hβ hλ0 hλ P bankLive cap hcap hFpot hBpot
    ratio base score F0 P0 B0 hF0 hB0 hratio hbase hscore e R hrare C0 hQ hK hC hcapC
    ha has d x hd hx hD hsmall hmF hFbound k hS hmP hP hf
end
end Step17Source.Occupied.Marked
