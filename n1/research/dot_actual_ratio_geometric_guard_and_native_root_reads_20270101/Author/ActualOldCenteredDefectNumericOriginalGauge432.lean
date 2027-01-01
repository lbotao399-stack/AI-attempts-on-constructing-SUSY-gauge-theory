import ActualOldCenteredDefectNumericFromWeakBall432
import ActualOldRegisteredGaugeAbsoluteReturn432

/-! Literal original actual complete physical defect numerical
price in the original gauge. Use the actual common proof gauge
only on the copied/held local reads, not an independent hDef. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
noncomputable section
open scoped BigOperators Matrix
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
variable (η Kf Kn Kcomp Kfine Kcoarse δ:ℝ)(hδ:0≤δ)
variable (A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn Kcomp Kfine Kcoarse)
local notation "G" => actualOldGeometricRootCap432 η
local notation "Kdb" => (Fintype.card HistDoubledTwo:ℝ)
local notation "Kcp" => (Fintype.card HistComplement:ℝ)
local notation "CM" => 3*Kdb*Kf*(step.L:ℝ)^2*G+3*4*Kn*G
local notation "CN" => 3*Kcp*Kcomp*G
local notation "RM" => 3*Kdb*(Kf/(step.L:ℝ)^2)*G+3*Kdb*Kn*G
local notation "RN" => 3*Kdb*Kcomp*G
local notation "Df" => actualOldWeakMixedCap432 η Kf δ step.L Rf
local notation "Dn" => actualOldWeakSameCap432 η Kn δ Rc
local notation "Dk" => actualOldWeakSameCap432 η Kcomp δ Rc
local notation "DM" => 3*Kdb*(step.L:ℝ)^4*Df+3*4*Dn
local notation "DN" => 3*Kcp*Dk
local notation "EM" => 3*Kdb*Df+3*Kdb*Dn
local notation "EN" => 3*Kdb*Dk
variable (hNM:N.val=step.L*M.val)(hRf:Rf≤R)(hRc:Rc≤R/step.L)
variable (cutC:Paper.Lattice M)
variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
variable (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
variable (gramBank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a))



variable (g:Site M.val→SU2)
local notation "gf"=>fun x:Site N.val=>g(physicalParent (m:=M.val) step.L x)
local notation "UG"=>actualOldLocalGaugeField432 gf U
local notation "UBG"=>actualOldLocalGaugeField432 gf Ubar
local notation "WG"=>actualOldLocalGaugeField432 g W
local notation "QG"=>actualOldLocalGaugeField432 g Q
local notation "XG"=>registeredOrdinaryInput S step row v UG UBG WG QG R

theorem actualOldCenteredDefectNumericOriginalGauge432(q:C)(k:Fin 2)(c:Fin 3)
    (D:ℕ)(hD:3*R+3≤D)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1) D,chord (UBG e)≤δ)
    (hCoarse:∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1) D,chord (WG e)≤δ):
    ∑j,|defectMatrix X.eval (q,k,c) j|≤9*(CM*EM+DM*RM+CN*EN+DN*RN):=by
  apply actualOldRegisteredDefectGaugeReturn432 steps step row hNM v U Ubar W Q R g q k
    (CM*EM+DM*RM+CN*EN+DN*RN) (by positivity) _ c
  intro a
  exact actualOldCenteredDefectNumericFromWeakBall432 steps step row v UG UBG WG QG R Rf Rc
    η Kf Kn Kcomp Kfine Kcoarse δ hδ A hNM hRf hRc cutC hMf hMn hN gramBank (q,k,a) D hD
    hFine hCoarse

end
end Step17Source.Occupied.Marked
