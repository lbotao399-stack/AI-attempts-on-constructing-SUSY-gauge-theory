import ActualOldNativeSelectedRemainingLiteralCaps432

/-! The original physical selected row with exact separated
fine/noise/complement weak cut-to-uncut Gram price. No artificial
mixed-scale cross term. The only local short-path data are literal
stored links in the actual copied Ubar and held W fields. -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "M0" => actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
local notation "N0" => actualOldUncutFlatN432 (M:=M) steps step row
variable (η Kf Kn Kcomp δ:ℝ)
local notation "G" => actualOldNativeLiftGeom432 η
local notation "Df" => actualOldWeakMixedCap432 η Kf δ step.L Rf
local notation "Dn" => actualOldWeakSameCap432 η Kn δ Rc
local notation "Dk" => actualOldWeakSameCap432 η Kcomp δ Rc
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)

theorem actualOldCenteredDefectSplitNumericFromContour432
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKc:0≤Kcomp)
    (hMf:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hMn:∀z a b,|actualPhysicalFourierCoefficient Mn z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hN:∀z a b,|actualPhysicalFourierCoefficient Nsym z a b|≤Kcomp*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hδ:0≤δ)(hNM:N.val=step.L*M.val)(hRf:Rf≤R)(hRc:Rc≤R/step.L)
    (hFlat:(M0).transpose*M0+(N0).transpose*N0=1)(q:CC C)
    (h:ActualOldDefectLocalPhysicalRead432 steps step row v U Ubar W Q R Rf Rc δ q):
    ∑j,|defectMatrix (X).eval q j|≤
      (36*Kf*(step.L:ℝ)^2*G)*(36*Df)+(36*(step.L:ℝ)^4*Df)*(36*(Kf/(step.L:ℝ)^2)*G)+
      ((12*Kn*G)*(36*Dn)+(12*Dn)*(36*Kn*G))+
      ((48*Kcomp*G)*(36*Dk)+(48*Dk)*(36*Kcomp*G)):=by
  let Cf:=36*Kf*(step.L:ℝ)^2*G
  let Rf0:=36*(Kf/(step.L:ℝ)^2)*G
  let dCf:=36*(step.L:ℝ)^4*Df
  let dRf:=36*Df
  let Cn:=12*Kn*G
  let Rn0:=36*Kn*G
  let dCn:=12*Dn
  let dRn:=36*Dn
  let Ck:=48*Kcomp*G
  let Rk0:=36*Kcomp*G
  let dCk:=48*Dk
  let dRk:=36*Dk
  have hCf:=
    actualOldNativeSelectedMfColLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf
      hη hKf hMf hNM q
  have hCn:=
    actualOldNativeSelectedNoiseCutColLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) q
  have hCk:∑p:K,|(X).N p q|≤Ck:=by
    change (∑p:K,|actualCanonicalGaugeCoefficient Nsym W (R/step.L) p.1 q.1.1
      p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|)≤_
    have hh:=actualOldNativeSameCutColumnCap432 Nsym η Kcomp hη hKc hN W (R/step.L) q.1.1
      (registeredDoubledFace q.1.2 q.2.1) q.2.2
    simpa [show Fintype.card HistComplement=16 by decide,show (3:ℝ)*16=48 by norm_num,Ck] using hh
  have hdCf:=
    actualOldNativeSelectedMfWeakColLiteral432 (N:=N) (M:=M) S step row Ubar R Rf δ η Kf
      hη hKf hMf hNM hRf hδ q h.fineCol
  have hdCn:=
    actualOldNativeSelectedNoiseWeakColLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L)
      Rc hRc δ hδ q h.coarseCol
  have hdCk:∑p:K,|(X).N p q-N0 p q|≤dCk:=by
    change (∑p:K,|actualCanonicalGaugeCoefficient Nsym W (R/step.L) p.1 q.1.1 p.2.1
      (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2-actualOldUncutFlatCanonical432 Nsym p.1 q.1.1
      p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|)≤_
    have hh:=actualOldNativeSameWeakColCap432 Nsym η Kcomp hη hKc hN W (R/step.L) Rc hRc δ hδ q.1.1
      (registeredDoubledFace q.1.2 q.2.1) q.2.2 h.coarseCol
    simpa [show Fintype.card HistComplement=16 by decide,show (3:ℝ)*16=48 by norm_num,dCk] using hh
  have hRf0:=fun p:FC F=>
    actualOldNativeSelectedMfFlatRowLiteral432 (N:=N) (M:=M) S step row η Kf
      hη hKf hMf p
  have hRn0:=fun p:BC B=>
    actualOldNativeSelectedSameFlatRowLiteral432 (M:=M) Mn η Kn hη hKn hMn p.1.1 p.1.2 p.2
  have hRk0:=fun p:K=>
    actualOldNativeSelectedSameFlatRowLiteral432 (M:=M) Nsym η Kcomp hη hKc hN p.1 p.2.1 p.2.2
  have hdRf:=fun (p:FC F) (hp:(X).M (.inl p) q≠0)=>
    actualOldNativeSelectedMfWeakRowLiteral432 (N:=N) (M:=M) S step row Ubar R Rf δ η Kf
      hη hKf hMf hRf hδ p (h.fineRow p hp)
  have hdRn:=fun (p:BC B) (hp:(X).M (.inr p) q≠0)=>
    actualOldNativeSelectedSameWeakRowLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L)
      Rc hRc δ hδ p.1.1 p.1.2 p.2 (h.noiseRow p hp)
  have hdRk:=fun (p:K) (hp:(X).N p q≠0)=>
    actualOldNativeSelectedSameWeakRowLiteral432 (M:=M) Nsym η Kcomp hη hKc hN W (R/step.L)
      Rc hRc δ hδ p.1 p.2.1 p.2.2 (h.compRow p hp)
  exact actualOldNativeSplitPhysicalGramCutSupported432 (X).M M0 (X).N N0 hFlat q
    Rf0 Cf dRf dCf Rn0 Cn dRn dCn Rk0 Ck dRk dCk
    hRf0 hCf hdRf hdCf hRn0 hCn hdRn hdCn hRk0 hCk hdRk hdCk
    (by dsimp [Rf0,actualOldNativeLiftGeom432];positivity) (by dsimp [dRf,actualOldWeakMixedCap432,actualOldNativeLiftGeom432];positivity)
    (by dsimp [Rn0,actualOldNativeLiftGeom432];positivity) (by dsimp [dRn,actualOldWeakSameCap432,actualOldNativeLiftGeom432];positivity)
    (by dsimp [Rk0,actualOldNativeLiftGeom432];positivity) (by dsimp [dRk,actualOldWeakSameCap432,actualOldNativeLiftGeom432];positivity)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCenteredDefectSplitNumericFromContour432
