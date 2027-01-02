import ActualOldNativeScheduledRegisteredStrongDefect432
import ActualOldNativeSameCutWeightedRow432
import ActualOldNativeInputCarryBoundedDefect432

/-! Exact actual scheduled before-period physical row constants for the
canonical affected owner. The fields are arbitrary original registered
U,Ubar,W,Q; hence signed actual channels are substituted literally.
Mixed sender/receiver growth L^-2/L² preserved; no uniform-before-L
assertion for the latter. The old defect row bound is volume independent. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
open MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (κmin D0:ℝ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J step.J κmin D0
local notation "Kc"=>actualOldNativeScheduledNCap432 J step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D0)
local notation "G"=>actualOldNativeLiftGeom432 η
local notation "H"=>actualOldNativeLiftGeom432 (η/2)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Dcap"=>1+G^2*(1296*Kf^2+432*Kn^2+1728*Kc^2)
local notation "Ecap"=>3*(Fintype.card HistTwo:ℝ)*Ke*G
local notation "ECcap"=>3*(Fintype.card HistTwo:ℝ)*Kec*G
local notation "Wcap"=>3*(Fintype.card HistTwo:ℝ)*Kec*H
local notation "Ccap"=>Real.sqrt (row).cdout+Wcap

theorem actualOldNativeScheduledAffectedRowCaps432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (ht:0≤v.tc)(hr:0<v.rsel)(hσ:v.rsel⁻¹≤η/2):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    (∀q:CC C,∑p:FC F,|X.M (.inl p) q|≤36*Kf*(step.L:ℝ)^2*G) ∧
    (∀p:FC F,∑q:CC C,|X.M (.inl p) q|≤36*(Kf/(step.L:ℝ)^2)*G) ∧
    (∀q:CC C,∑p:BC B,|X.M (.inr p) q|≤12*Kn*G) ∧
    (∀p:BC B,∑q:CC C,|X.M (.inr p) q|≤36*Kn*G) ∧
    (∀p:F,∀a:Fin 3,∑q:F×Fin 3,|X.ell (p,a) q|≤Ecap) ∧
    (∀q:F×Fin 3,∑p:F×Fin 3,|X.ell p q|≤Ecap) ∧
    (∀p:C,∀a:Fin 3,∑q:C×Fin 3,|X.ellc (p,a) q|≤ECcap) ∧
    (∀q:C×Fin 3,∑p:C×Fin 3,|X.ellc p q|≤ECcap) ∧
    (∀p:C,∀a:Fin 3,∑q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Wcap) ∧
    (∀q:CC C,|carry X.eval q|≤Ccap*v.tc) ∧
    (∀q:CC C,∑p:CC C,|defectMatrix X.eval q p|≤Dcap):=by
  dsimp only
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hNRate,hEf,hEc⟩:=Rates
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Ell:=restrictActualRealMomentum (actualEllSymbol S (row).σfine (row).cdfine (row).fineRoot)
  let Ellc:=restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) (row).σout (row).cdout (row).outRoot)
  let Mn:=restrictActualRealMomentum (actualOrdinaryMn S step row)
  have hw:0≤Wcap:=by unfold actualOldNativeLiftGeom432;positivity
  have hWeighted:∀p:C,∀a:Fin 3,∑q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Wcap:=by
    intro p a
    have hh:=actualOldNativeSameCutWeightedRow432 Ellc η Kec (v.rsel⁻¹) hη hKec (by positivity) hσ hEc W (R/step.L) p.1 p.2 a
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll,registeredFaceDistance,div_eq_mul_inv,mul_comm] using hh
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hWeighted,?_,?_⟩
  · exact fun q=>actualOldNativeSelectedMfColLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf hη hKf hMf hNM q
  · exact fun p=>actualOldNativeSelectedMfCutRowLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf hη hKf hMf p
  · exact fun q=>actualOldNativeSelectedNoiseCutColLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) q
  · exact fun p=>actualOldNativeSelectedSameCutRowLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) p.1.1 p.1.2 p.2
  · intro p a
    have hh:=actualOldNativeSameCutRowCap432 Ell η Ke hη hKe hEf U R p.1 p.2 a
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput] using hh
  · intro q
    have hh:=actualOldNativeSameCutColumnCap432 Ell η Ke hη hKe hEf U R q.1.1 q.1.2 q.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput] using hh
  · intro p a
    have hh:=actualOldNativeSameCutRowCap432 Ellc η Kec hη hKec hEc W (R/step.L) p.1 p.2 a
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll] using hh
  · intro q
    have hh:=actualOldNativeSameCutColumnCap432 Ellc η Kec hη hKec hEc W (R/step.L) q.1.1 q.1.2 q.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll] using hh
  · exact fun q=>actualOldNativeInputCarryAllAbs432 X Wcap hw ht hWeighted q
  · exact fun q=>actualOldNativeScheduledRegisteredStrongDefect432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM v U Ubar W Q R q
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledAffectedRowCaps432
