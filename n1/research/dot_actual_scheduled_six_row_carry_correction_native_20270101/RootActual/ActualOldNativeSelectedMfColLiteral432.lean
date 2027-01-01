import ActualOldNativeMixedPhysicalRows432
import ActualOldNativeDoubledPhysicalChart432
import ActualOldNativeSplitPhysicalGramCutSupported432

/-! The original physical selected row with exact separated
fine/noise/complement weak cut-to-uncut Gram price. No artificial
mixed-scale cross term. The only local short-path data are literal
stored links in the actual copied Ubar and held W fields. -/
noncomputable section
set_option maxHeartbeats 300000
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
variable (η Kf Kn Kcomp Kfine Kcoarse δ:ℝ)
variable (A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn Kcomp Kfine Kcoarse)
local notation "G" => actualOldNativeLiftGeom432 η
local notation "Df" => actualOldWeakMixedCap432 η Kf δ step.L Rf
local notation "Dn" => actualOldWeakSameCap432 η Kn δ Rc
local notation "Dk" => actualOldWeakSameCap432 η Kcomp δ Rc
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)

structure ActualOldDefectLocalPhysicalRead432(q:CC C):Prop where
  fineCol:actualOldPhysicalMixedColWeak432 step Ubar Rf δ q.1.1
  coarseCol:actualOldPhysicalSameColWeak432 W Rc δ q.1.1
  fineRow:∀p:FC F,(X).M (.inl p) q≠0→actualOldPhysicalMixedRowWeak432 step Ubar Rf δ p.1.1
  noiseRow:∀p:BC B,(X).M (.inr p) q≠0→actualOldPhysicalSameRowWeak432 W Rc δ p.1.1
  compRow:∀p:K,(X).N p q≠0→actualOldPhysicalSameRowWeak432 W Rc δ p.1

theorem actualOldNativeBCPhysicalSum432(n:ℕ)(f:Site n×Fin 4×Fin 3→ℝ):
    (∑p:BC (RegisteredBond n),f (p.1.1,p.1.2,p.2))=∑q:Site n×Fin 4×Fin 3,f q:=by
  exact Fintype.sum_equiv (Equiv.prodAssoc (Site n) (Fin 4) (Fin 3)) _ _ (fun p=>rfl)

theorem actualOldNativeDoubledPhysicalSumExplicit432(n:ℕ)(f:Site n×HistDoubledTwo×Fin 3→ℝ):
    (∑p:FC (RegisteredFace n),f (p.1.1,registeredDoubledFace p.1.2 p.2.1,p.2.2))=∑z:Site n×HistDoubledTwo×Fin 3,f z:=by
  exact actualOldNativeDoubledPhysicalSum432 n f

theorem actualOldNativeSelectedMfColLiteral432
    (S0:ActualDiagonalPoleSplit)(step0:ActualOrdinaryHistoryStep)(row0:ActualOrdinaryRowConstants)
    (Ubar0:Config N.val)(R0:ℕ)(η0 K0:ℝ)(hη:0<η0)(hK:0≤K0)
    (hc:∀r z a b,actualOldMixedCoeffWeight432 S0 step0 row0 r z a b≤
      K0/(step0.L:ℝ)^2*Real.exp (-η0*((canonicalRoute z).length:ℝ)))
    (hNM:N.val=step0.L*M.val)(q:CC C):
    ∑p:FC F,|registeredOrdinaryMf S0 step0 row0 Ubar0 R0 p.1.1 q.1.1
        (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|≤
      36*K0*(step0.L:ℝ)^2*actualOldNativeLiftGeom432 η0:=by
  let f:=fun p:Site N.val×HistDoubledTwo×Fin 3=>|registeredOrdinaryMf S0 step0 row0 Ubar0 R0 p.1 q.1.1
     p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|
  calc
    _=∑p:FC F,f (p.1.1,registeredDoubledFace p.1.2 p.2.1,p.2.2):=rfl
    _=∑z:Site N.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 N.val f
    _≤_:=actualOldNativeMixedCutColumnCap432 (N:=N) (M:=M) S0 step0 row0 Ubar0 R0 η0 K0 hη hK hc hNM q.1.1
      (registeredDoubledFace q.1.2 q.2.1,q.2.2)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedMfColLiteral432
