import ActualOldUncutFlatContourRowCap432
import ActualOldCenteredFlatPhysicalTwoStrikeFromSource432

/-! Actual current old physical defect in a local common weak gauge.
All numerical row/column caps/differences come from the actual
contour bank and true finite old M/N. The whole Gram is the actual
full uncut physical DFT theorem. Only actual local short-path
read receipts remain, not independently supplied defect bounds. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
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

structure ActualOldDefectLocalPhysicalRead432(q:CC C):Prop where
  fineCol:actualOldPhysicalMixedColWeak432 step Ubar Rf δ q.1.1
  coarseCol:actualOldPhysicalSameColWeak432 W Rc δ q.1.1
  fineRow:∀p:FC F,X.M (.inl p) q≠0→actualOldPhysicalMixedRowWeak432 step Ubar Rf δ p.1.1
  noiseRow:∀p:BC B,X.M (.inr p) q≠0→actualOldPhysicalSameRowWeak432 W Rc δ p.1.1
  compRow:∀p:K,X.N p q≠0→actualOldPhysicalSameRowWeak432 W Rc δ p.1

theorem actualOldCenteredDefectNumericFromContour432(q:CC C)
    (h:ActualOldDefectLocalPhysicalRead432 steps step row v U Ubar W Q R Rf Rc δ q):
    ∑j,|defectMatrix X.eval q j|≤CM*EM+DM*RM+CN*EN+DN*RN:=by
  have hMCol:∑p:InputRow F B,|X.M p q|≤CM:=by
    rw [Fintype.sum_sum_type]
    exact add_le_add
      ((actualOldPhysicalMfColReceipt432 S step row v U Ubar W Q R hNM q).trans
        (actualOldMixedFourierColMomentCap432 S step row η Kf A.ηpos A.fineNonneg A.mf R _))
      ((actualOldPhysicalMnColReceipt432 S step row v U Ubar W Q R q).trans
        (actualOldSameFourierColMomentCap432 _ η Kn A.ηpos A.noiseNonneg A.mn (R/step.L) _))
  have hNCol:∑p:K,|X.N p q|≤CN:=
    (actualOldPhysicalNColReceipt432 S step row v U Ubar W Q R q).trans
      (actualOldSameFourierColMomentCap432 _ η Kcomp A.ηpos A.compNonneg A.comp (R/step.L) _)
  have hMDiff:∑p:InputRow F B,|X.M p q-M0 p q|≤DM:=by
    rw [Fintype.sum_sum_type]
    exact add_le_add
      (actualOldWeakPhysicalMfCol432 steps step row v U Ubar W Q R Rf
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A hNM hRf q h.fineCol)
      (actualOldWeakPhysicalMnCol432 steps step row v U Ubar W Q R Rc
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A hRc q h.coarseCol)
  have hNDiff:∑p:K,|X.N p q-N0 p q|≤DN:=
    actualOldWeakPhysicalNCol432 steps step row v U Ubar W Q R Rc
      η Kf Kn Kcomp Kfine Kcoarse δ hδ A hRc q h.coarseCol
  have hMFlat:∀p:InputRow F B,∑j,|M0 p j|≤RM:=by
    intro p
    rcases p with f|b
    · simp only [actualOldUncutFlatM432,Fintype.sum_prod_type]
      rw [actualOldDoubledFaceColorSum432]
      exact (actualOldUncutFlatMixedRowCap432 S step row η Kf A.ηpos A.fineNonneg A.mf
        f.1.1 (registeredDoubledFace f.1.2 f.2.1) f.2.2).trans (by positivity)
    · simp only [actualOldUncutFlatM432,Fintype.sum_prod_type]
      rw [actualOldDoubledFaceColorSum432]
      exact (actualOldUncutFlatSameLevelRowCap432 _ η Kn A.ηpos A.noiseNonneg A.mn
        b.1.1 b.1.2 b.2).trans (by positivity)
  have hNFlat:∀p:K,∑j,|N0 p j|≤RN:=by
    intro p
    simp only [actualOldUncutFlatN432,Fintype.sum_prod_type]
    rw [actualOldDoubledFaceColorSum432]
    exact actualOldUncutFlatSameLevelRowCap432 _ η Kcomp A.ηpos A.compNonneg A.comp p.1 p.2.1 p.2.2
  have hMLocal:∀p:InputRow F B,X.M p q≠0→∑j,|X.M p j-M0 p j|≤EM:=by
    intro p hp
    rcases p with f|b
    · exact (actualOldWeakPhysicalMfRow432 steps step row v U Ubar W Q R Rf
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A hRf f (h.fineRow f hp)).trans (by positivity)
    · exact (actualOldWeakPhysicalMnRow432 steps step row v U Ubar W Q R Rc
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A hRc b (h.noiseRow b hp)).trans (by positivity)
  have hNLocal:∀p:K,X.N p q≠0→∑j,|X.N p j-N0 p j|≤EN:=fun p hp=>
    actualOldWeakPhysicalNRow432 steps step row v U Ubar W Q R Rc
      η Kf Kn Kcomp Kfine Kcoarse δ hδ A hRc p (h.compRow p hp)
  exact actualOldCenteredPhysicalDefectFromSource432 steps step row X hNM hMf hMn hN
    gramBank cutC q CM DM RM EM CN DN RN EN
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hMCol hMDiff hMFlat hMLocal hNCol hNDiff hNFlat hNLocal

end
end Step17Source.Occupied.Marked
