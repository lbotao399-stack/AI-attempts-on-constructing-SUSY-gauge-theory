import ActualOldNativeOriginalPreScalar432
import OriginalActualOwnerFineFromCarry851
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
open XuGap.ActualNativeReserveFromCarry851 XuGap.ActualOwnerFineFromCarry851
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

theorem actualOldNativeScheduledPreScalar432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (δ Wth:ℝ)(hδ:0<δ)(hcd:0<(row).cdfine)(hbf:0<v.bf)
    (hW0:0≤Wth)
    (hL1:24*(36*Kf*G)*Ccap≤(step.L:ℝ)^2*(Real.sqrt (row).cdfine*δ))
    (hL2:12*(36*Kf*G)*Ccap*Real.sqrt (row).cdfine≤(step.L:ℝ)^2*v.bf)
    (hL3:24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤(step.L:ℝ)^2*v.bf)
    (hW:24*(36*Kn*G)*Ccap≤Real.sqrt κmin*Wth):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    let Bfine:=36*(Kf/(step.L:ℝ)^2)*G
    let Bnoise:=36*Kn*G
    24*Bfine*carryCap X Wcap≤Real.sqrt X.cd*δ ∧
    12*Bfine*carryCap X Wcap*Real.sqrt X.cd≤X.bf ∧
    24*Bfine*carryCap X Wcap*Ecap*(nativeCountCap X+1)≤X.bf ∧
    24*Bnoise*carryCap X Wcap≤Real.sqrt X.κ*Wth:=by
  dsimp only
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hNRate,hEf,hEc⟩:=Rates
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  have hG:0≤G:=by unfold actualOldNativeLiftGeom432;positivity
  have hH:0≤H:=by unfold actualOldNativeLiftGeom432;positivity
  have hw:0≤Wcap:=by positivity
  have hcc:carryCap X Wcap≤Ccap:=by
    unfold carryCap
    change max (Real.sqrt (row).cdout) Wcap≤Real.sqrt (row).cdout+Wcap
    exact max_le (le_add_of_nonneg_right hw) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hLr:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hh:=actualOldNativeOriginalPreScalar432 (step.L:ℝ) δ (row).cdfine v.bf step.κ κmin
    (36*Kf*G) (36*Kn*G) Ccap Ecap (nativeCountCap X) (carryCap X Wcap) Wth
    hLr hδ hcd hbf hmin hκs (by positivity) (by positivity) (by positivity) (by positivity)
    (by unfold nativeCountCap;positivity) (carryCapNonneg X Wcap) hcc hL1 hL2 hL3 hW hW0
  have he:36*(Kf/(step.L:ℝ)^2)*G=(36*Kf*G)/(step.L:ℝ)^2:=by ring
  rw [he]
  exact hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledPreScalar432
