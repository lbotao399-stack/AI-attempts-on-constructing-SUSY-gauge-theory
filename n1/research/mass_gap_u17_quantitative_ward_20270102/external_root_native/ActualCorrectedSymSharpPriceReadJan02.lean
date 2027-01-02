import ActualCorrectedSymSharpWickReadJan02
import ActualCorrectedCompactPriceAgreeJan02
import ActualExplicitSharpNineMajorantsJan02
import ActualCorrectedSymShapeTriangleJan02

/-! The literal physical nine-price read maps. Source-only pending native
replay. All prices are the actual composed positive prices, not physical
coefficient equality at different fills. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualColorLabelMajorantJan02
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

variable {I J Read:Type}
theorem actualPriceSelfFromTriangleJan02 {A:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A)
    (h:ActualPhysicalShapeTriangleJan02 u u u):
    ∀i j p,u.shape i j p=p:=by
  intro i j p
  exact (u.shape i j).injective (h i j p)

variable {N M:ℕ+}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F' V V':Paper.GaugeField N)(W W':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF rV:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hX:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hF:∀e,(∀b∈rF e,agree b)→F e=F' e)
variable (hV:∀e,(∀b∈rV e,agree b)→V e=V' e)
variable (hW:∀e,(∀b∈rC e,agree b)→W e=W' e)
variable (G G':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (g:ActualCountablePathReadAgreement432 G G' agree)(ω:ℂ)
local notation "S0" =>actualOldHistoryCurrentS432 s X cutF a rX
local notation "S1" =>actualOldHistoryCurrentS432 s X' cutF a rX
local notation "P0" =>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "P0'" =>actualOldHistorySymCurrentP0432 hs F' cutF η K a rF
local notation "P1" =>actualOldHistorySymCurrentP1432 hs V cutF η K a rV
local notation "P1'" =>actualOldHistorySymCurrentP1432 hs V' cutF η K a rV
local notation "H0" =>actualOldHistorySymCurrentH432 hs s W cutC η K a rC
local notation "H1" =>actualOldHistorySymCurrentH432 hs s W' cutC η K a rC
local notation "B0" =>actualOldHistorySymCurrentB432 hs F cutF η K a rF G
local notation "B1" =>actualOldHistorySymCurrentB432 hs F' cutF η K a rF G'
local notation "A0" =>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X cutF rX a
local notation "A1" =>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X' cutF rX a
local notation "E0" =>actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X F W cutF cutC η K a rX rF rC G ω 0
local notation "E1" =>actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X' F' W' cutF cutC η K a rX rF rC G' ω 0
local notation "Z0" =>actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X F W cutF cutC η K a rX rF rC G ω 0
local notation "Z1" =>actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X' F' W' cutF cutC η K a rX rF rC G' ω 0
local notation "raw0" =>actualCorrectedSymWickRawExplicitJan02 hs s X F W cutF cutC η K a rX rF rC G ω
local notation "raw1" =>actualCorrectedSymWickRawExplicitJan02 hs s X' F' W' cutF cutC η K a rX rF rC G' ω
local notation "flat0" =>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rF rC (G.scale 0) 0
local notation "flat1" =>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rF rC (G'.scale 0) 0
local notation "eg0" =>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 G (G.scale 0))
local notation "eg1" =>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 G' (G'.scale 0))
local notation "ep0" => actualGroupedEndDifference raw0.Ep flat0.Ep
  (actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) W (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC G (G.scale 0) eg0 ω 0).shape
  (fun i=>actualSmoothRoot s.L i.1) X rX a
local notation "ep1" => actualGroupedEndDifference raw1.Ep flat1.Ep
  (actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) F' (fun _=>1) W' (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC G' (G'.scale 0) eg1 ω 0).shape
  (fun i=>actualSmoothRoot s.L i.1) X' rX a
local notation "eh0" => actualGroupedEndDifference raw0.Eh flat0.Eh
  (actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) W (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC G (G.scale 0) eg0 ω 0).shape Prod.fst X rX a
local notation "eh1" => actualGroupedEndDifference raw1.Eh flat1.Eh
  (actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) F' (fun _=>1) W' (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC G' (G'.scale 0) eg1 ω 0).shape Prod.fst X' rX a
local notation "uS" => (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 S0 S1)
local notation "uA" => (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 A0 A1)
local notation "uP" =>actualOldHistorySymmetricProjectionIso432 hs F F' cutF η K a rF rF 1
local notation "uV" =>actualOldHistorySymmetricProjectionIso432 hs V V' cutF η K a rV rV 1
local notation "uH" =>actualOldHistorySymmetricProjectionIso432 (hs++[s]) W W' cutC η K a rC rC s.L
local notation "uB" =>(ActualOldColorPathLiftIso432.refl ActualCountableColorPath.one).add (g.liftIso.stationaryC uP)
local notation "uE" =>actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' g.liftIso ω ω 0 0
local notation "uZ" =>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' g.liftIso ω ω 0 0
local notation "uKT" =>actualCorrectedSymKTBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' g.liftIso ω ω
local notation "uEp" =>actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' g.liftIso ω ω
local notation "uEh" =>actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' g.liftIso ω ω
local notation "hSharp" =>actualCorrectedSymActualSharpWickReadJan02 hs s X X' F F' V V' W W'
  cutF cutC η K a rX rF rV rC hX hF hV hW G G' g ω

variable (pS:ActualColorLabelMajorantJan02 S0)(qS:ActualColorLabelMajorantJan02 S1)
variable (pP:ActualColorLabelMajorantJan02 P0)(qP:ActualColorLabelMajorantJan02 P0')
variable (pV:ActualColorLabelMajorantJan02 P1)(qV:ActualColorLabelMajorantJan02 P1')
variable (pH:ActualColorLabelMajorantJan02 H0)(qH:ActualColorLabelMajorantJan02 H1)
variable (pG:ActualColorLabelMajorantJan02 G)(qG:ActualColorLabelMajorantJan02 G')
variable (pA:ActualColorLabelMajorantJan02 A0)(qA:ActualColorLabelMajorantJan02 A1)
variable (pE:ActualColorLabelMajorantJan02 E0)(qE:ActualColorLabelMajorantJan02 E1)
variable (pEp:ActualColorLabelMajorantJan02 ep0)(qEp:ActualColorLabelMajorantJan02 ep1)
variable (pEh:ActualColorLabelMajorantJan02 eh0)(qEh:ActualColorLabelMajorantJan02 eh1)
variable (pf:ActualColorLabelMajorantJan02 (actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a))
variable (qf:ActualColorLabelMajorantJan02 (actualOldHistoryFreeParticleEndBank432 hs s X' cutF rX a))
variable (ph:ActualColorLabelMajorantJan02 (actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a))
variable (qh:ActualColorLabelMajorantJan02 (actualOldHistoryFreeHoleEndBank432 hs s X' cutF rX a))
local notation "pB" => ActualColorLabelMajorantJan02.one.add (actualColorStationaryCMajorantJan02 G P0 pG pP)
local notation "qB" => ActualColorLabelMajorantJan02.one.add (actualColorStationaryCMajorantJan02 G' P0' qG qP)
local notation "pZ" => actualCompressionCountableInverseMajorantJan02 A0 E0 pA pE
local notation "qZ" => actualCompressionCountableInverseMajorantJan02 A1 E1 qA qE
local notation "PN" =>actualCorrectedSymSharpNineMajorantsJan02 hs s X F V W cutF cutC η K a rX rF rV rC G ω pS pB pP pH pZ pV pf ph pEp pEh
local notation "QN" =>actualCorrectedSymSharpNineMajorantsJan02 hs s X' F' V' W' cutF cutC η K a rX rF rV rC G' ω qS qB qP qH qZ qV qf qh qEp qEh

/-- These are the nine source fields of the actual master price transport;
the proof uses actual sharp read shape, not a price-compatible arbitrary iso. -/
theorem actualCorrectedSymSharpNinePriceReadJan02
    (hS:PriceAgree uS pS qS)(hP:PriceAgree uP pP qP)(hVprice:PriceAgree uV pV qV)
    (hH:PriceAgree uH pH qH)(hG:PriceAgree g.liftIso pG qG)(hA:PriceAgree uA pA qA)
    (hE:PriceAgree uE pE qE)
    (hEpprice:∀i j p,pEp.price i j p=qEp.price i j (uEp.shape i j p))
    (hEhprice:∀i j p,pEh.price i j p=qEh.price i j (uEh.shape i j p))
    (hfprice:∀i j p,pf.price i j p=qf.price i j p)
    (hhprice:∀i j p,ph.price i j p=qh.price i j p):
    PriceAgree hSharp.plus.liftIso PN.plus QN.plus ∧
    PriceAgree hSharp.J.liftIso PN.J QN.J ∧
    PriceAgree hSharp.minus.liftIso PN.minus QN.minus ∧
    PriceAgree hSharp.P.liftIso PN.P QN.P ∧
    PriceAgree hSharp.Pc.liftIso PN.Pc QN.Pc ∧
    PriceAgree hSharp.M0.liftIso PN.M0 QN.M0 ∧
    PriceAgree hSharp.Mc.liftIso PN.Mc QN.Mc ∧
    PriceAgree hSharp.Ep.liftIso PN.Ep QN.Ep ∧
    PriceAgree hSharp.Eh.liftIso PN.Eh QN.Eh:=by
  have hb:PriceAgree uB pB qB:=priceAgree_add _ _ (priceAgree_refl _) (priceAgree_stationaryC uP g.liftIso hP hG)
  have hz:PriceAgree uZ pZ qZ:=priceAgree_compressionInverse uA uE hA hE
  have hk:PriceAgree uKT
      (actualColorKTMajorantJan02 S0 H0 P0 B0 pS pP pB pH Z0 pZ ω)
      (actualColorKTMajorantJan02 S1 H1 P0' B1 qS qP qB qH Z1 qZ ω):=
    priceAgree_KT uS uP uB uH uZ hS hP hb hH hz ω
  have hm:=priceAgree_mul _ _ (priceAgree_mul uB _ hb (priceAgree_left uKT hk)) (priceAgree_AF uS hS ω)
  have hmc:=priceAgree_add _ _ (priceAgree_refl _) (priceAgree_scale _ hm (-1))
  have hpc:=priceAgree_add _ _ (priceAgree_refl _) (priceAgree_scale uV hVprice (-1))
  have kt:=actualCorrectedSymKTReadLiftIsoJan02 hs s X X' F F' W W' cutF cutC η K a
    rX rF rC hX hF hW G G' g ω
  have ep:=actualCorrectedSymParticleReadLiftIsoJan02 hs s X X' F F' W W' cutF cutC η K a
    rX rF rC hX hF hW G G' g ω
  have eh:=actualCorrectedSymHoleReadLiftIsoJan02 hs s X X' F F' W W' cutF cutC η K a
    rX rF rC hX hF hW G G' g ω
  have vv:=actualOldHistorySymmetricProjectionReadLiftIso432 hs V V' cutF η K a rV 1 hV
  have ff:=actualOldHistorySymmetricProjectionReadLiftIso432 hs F F' cutF η K a rF 1 hF
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j p;rfl
  · intro i j p;rfl
  · intro i j p;rfl
  · intro i j p
    simpa [actualCorrectedSymSharpNineMajorantsJan02,actualCorrectedSymActualSharpWickReadJan02,
      actualCorrectedSymLiteralSharpWickAgreementJan02,ActualCountablePathReadAgreement432.liftIso,vv] using hVprice i j p
  · intro i j p
    simpa [actualCorrectedSymSharpNineMajorantsJan02,actualCorrectedSymActualSharpWickReadJan02,
      actualCorrectedSymLiteralSharpWickAgreementJan02,ActualCountablePathReadAgreement432.liftIso,
      ActualCountablePathReadAgreement432.add,ActualCountablePathReadAgreement432.scale,vv] using hpc i j p
  · intro i j p
    simpa [actualCorrectedSymSharpNineMajorantsJan02,actualBuildPhysicalWickMajorantsJan02,actualColorInternalMajorantJan02,
      actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,actualBuildPhysicalWickReadAgreement432,
      ActualCountablePathReadAgreement432.internal,actualCorrectedSymLiteralBAgreementJan02,
      ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
      ActualOldColorPathLiftIso432.stationaryC,actualFirstVariableSmoothReadAgreement432,
      ActualCountablePathReadAgreement432.liftIso,kt,ff] using hm i j p
  · intro i j p
    simpa [actualCorrectedSymSharpNineMajorantsJan02,actualBuildPhysicalWickMajorantsJan02,actualColorInternalMajorantJan02,
      actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,actualBuildPhysicalWickReadAgreement432,
      ActualCountablePathReadAgreement432.internal,actualCorrectedSymLiteralBAgreementJan02,
      ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,ActualOldColorPathLiftIso432.stationaryC,
      actualFirstVariableSmoothReadAgreement432,ActualCountablePathReadAgreement432.liftIso,
      ActualCountablePathReadAgreement432.add,ActualCountablePathReadAgreement432.scale,kt,ff] using hmc i j p
  · intro i j p
    cases p with
    | inl p=>exact hfprice i j p
    | inr p=>
      simpa [actualCorrectedSymSharpNineMajorantsJan02,actualCorrectedSymActualSharpWickReadJan02,
        actualCorrectedSymLiteralSharpWickAgreementJan02,actualOldGroupedEndReadAgreement432,
        ActualCountablePathReadAgreement432.add,ActualCountablePathReadAgreement432.liftIso] using hEpprice i j p
  · intro i j p
    cases p with
    | inl p=>exact hhprice i j p
    | inr p=>
      simpa [actualCorrectedSymSharpNineMajorantsJan02,actualCorrectedSymActualSharpWickReadJan02,
        actualCorrectedSymLiteralSharpWickAgreementJan02,actualOldGroupedEndReadAgreement432,
        ActualCountablePathReadAgreement432.add,ActualCountablePathReadAgreement432.liftIso] using hEhprice i j p
end
end Step17Source.Occupied.Marked
