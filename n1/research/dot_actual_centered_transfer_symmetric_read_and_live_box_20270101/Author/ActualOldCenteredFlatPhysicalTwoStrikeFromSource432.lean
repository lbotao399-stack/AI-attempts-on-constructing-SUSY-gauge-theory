import ActualOldFlatPhysicalTwoStrike432
import ActualOldUncutCenteredPhysicalLinearTransfer432

/-! Algebraic two-strike bounds on the literal current raw matrices
and actual uncut flat old row matrices. Short local path errors and
complete omitted tails enter rooted sums, not an arbitrary local
Gram. Exact flat physical transfer/Gram rebind has named receipt
on these actual definitions. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
open scoped BigOperators Matrix

variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "In" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "M0" => actualOldUncutFlatM432 (N:=N)(M:=M) steps step row
local notation "N0" => actualOldUncutFlatN432 (N:=N)(M:=M) steps step row
variable (X:In)
variable (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(A:FirstStationaryPotential N)(B0:FirstStationaryPotential M)
local notation "e0" => actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC A B0
local notation "e0c" => actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0

private theorem actualOldCenteredFlatPhysicalMismatch432(q:CC C)
    (hTransfer:M0ᵀ *ᵥ e0=e0c)
    (C0 E0 D0 R0 P0:ℝ)(hE0:0≤E0)(hR0:0≤R0)
    (hCol:∑p:InputRow F B,|X.M p q|≤C0)
    (hDiffCol:∑p:InputRow F B,|X.M p q-M0 p q|≤D0)
    (hFlat:∀p,|e0 p|≤E0)
    (hLocal:∀p,X.M p q≠0→|eAll X.eval p-e0 p|≤R0)
    (hCoarse:|X.eval.coarse q-e0c q|≤P0):
    |(X.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q|≤D0*E0+C0*R0+P0:=by
  have he:(X.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q=
      (∑p,(X.M p q-M0 p q)*e0 p)+(∑p,X.M p q*(eAll X.eval p-e0 p))+(e0c q-X.eval.coarse q):=by
    rw [←hTransfer]
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,←Finset.sum_sub_distrib,
      ←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  have h1:|(∑p,(X.M p q-M0 p q)*e0 p)|≤D0*E0:=by
    calc
      _≤∑p,|(X.M p q-M0 p q)*e0 p|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p,|X.M p q-M0 p q|*E0:=by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFlat p) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hDiffCol hE0
  have h2:|(∑p,X.M p q*(eAll X.eval p-e0 p))|≤C0*R0:=by
    calc
      _≤∑p,|X.M p q*(eAll X.eval p-e0 p)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p,|X.M p q|*R0:=by
        apply Finset.sum_le_sum
        intro p _
        by_cases h:X.M p q=0
        · simp [h]
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hLocal p h) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hCol hR0
  have h3:|e0c q-X.eval.coarse q|≤P0:=by rwa [abs_sub_comm]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans
    (add_le_add (add_le_add h1 h2) h3)

private theorem actualOldCenteredFlatPhysicalDefect432(q:CC C)
    (hGram:M0ᵀ*M0+N0ᵀ*N0=1)
    (CM DM RM EM CN DN RN EN:ℝ)
    (hCM:0≤CM)(hRM:0≤RM)(hEM:0≤EM)(hCN:0≤CN)(hRN:0≤RN)(hEN:0≤EN)
    (hMCol:∑p,|X.M p q|≤CM)(hMDiff:∑p,|X.M p q-M0 p q|≤DM)
    (hMFlat:∀p,∑j,|M0 p j|≤RM)
    (hMLocal:∀p,X.M p q≠0→∑j,|X.M p j-M0 p j|≤EM)
    (hNCol:∑p,|X.N p q|≤CN)(hNDiff:∑p,|X.N p q-N0 p q|≤DN)
    (hNFlat:∀p,∑j,|N0 p j|≤RN)
    (hNLocal:∀p,X.N p q≠0→∑j,|X.N p j-N0 p j|≤EN):
    ∑j,|defectMatrix X.eval q j|≤CM*EM+DM*RM+CN*EN+DN*RN:=by
  have hm:=actualOldGramTwoStrike432 X.M M0 q CM DM RM EM hCM hRM hEM hMCol hMDiff hMFlat hMLocal
  have hn:=actualOldGramTwoStrike432 X.N N0 q CN DN RN EN hCN hRN hEN hNCol hNDiff hNFlat hNLocal
  have he:∀j,defectMatrix X.eval q j= -(X.Mᵀ*X.M-M0ᵀ*M0) q j-(X.Nᵀ*X.N-N0ᵀ*N0) q j:=by
    intro j
    unfold defectMatrix
    rw [←hGram]
    simp only [Matrix.sub_apply,Matrix.add_apply]
    ring
  calc
    _≤∑j,(|(X.Mᵀ*X.M-M0ᵀ*M0) q j|+|(X.Nᵀ*X.N-N0ᵀ*N0) q j|):=by
      apply Finset.sum_le_sum
      intro j _
      rw [he]
      exact (abs_sub _ _).trans_eq (by rw [abs_neg])
    _≤_:=by rw [Finset.sum_add_distrib];linarith
variable (hNM:N.val=step.L*M.val)(hodd:step.L%2=1)(hκ:0<step.κ)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
variable (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
variable (hellF:ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)))
variable (hellC:ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualEllSymbol O row.σout row.cdout row.outRoot)))
variable (linearBank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)
variable (gramBank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a))
variable (lift:I→LiftVector)(r0:I)(σ:Paper.Lattice M→FrameOrder)
variable (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
  lift x=actualFirstVariableOffset step.L step.J d)
variable (read:ActualOrdinaryJointPatchRead432 step
  (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
local notation "eC" => actualOldUncutCenteredFlatFineLinear432 steps step row
  (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF cutC A B0

/-- Actual corrected transfer discharges the physical hTransfer.
The remaining bounds are true local original raw weak-frame/predictor,
cut completeness and bare contour sums, not arbitrary fit. -/
theorem actualOldCenteredPhysicalMismatchFromSource432(q:CC C)
    (C0 E0 D0 R0 P0:ℝ)(hE0:0≤E0)(hR0:0≤R0)
    (hCol:∑p:InputRow F B,|X.M p q|≤C0)
    (hDiffCol:∑p:InputRow F B,|X.M p q-M0 p q|≤D0)
    (hFlat:∀p,|eC p|≤E0)
    (hLocal:∀p,X.M p q≠0→|eAll X.eval p-eC p|≤R0)
    (hCoarse:|X.eval.coarse q-e0c q|≤P0):
    |(X.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q|≤D0*E0+C0*R0+P0:=by
  have ht:=actualOldUncutCenteredPhysicalLinearTransfer432 steps step row hNM hodd hκ
    hMf hMn hellF hellC linearBank cutC cutF lift r0 σ hcover read A B0
  exact actualOldCenteredFlatPhysicalMismatch432 steps step row X
    (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF cutC A B0
    q ht C0 E0 D0 R0 P0 hE0 hR0 hCol hDiffCol hFlat hLocal hCoarse

/-- Actual corrected full physical DFT discharges hGram; only
true localized path differences and derivative prices remain. -/
theorem actualOldCenteredPhysicalDefectFromSource432(q:CC C)
    (CM DM RM EM CN DN RN EN:ℝ)
    (hCM:0≤CM)(hRM:0≤RM)(hEM:0≤EM)(hCN:0≤CN)(hRN:0≤RN)(hEN:0≤EN)
    (hMCol:∑p,|X.M p q|≤CM)(hMDiff:∑p,|X.M p q-M0 p q|≤DM)
    (hMFlat:∀p,∑j,|M0 p j|≤RM)
    (hMLocal:∀p,X.M p q≠0→∑j,|X.M p j-M0 p j|≤EM)
    (hNCol:∑p,|X.N p q|≤CN)(hNDiff:∑p,|X.N p q-N0 p q|≤DN)
    (hNFlat:∀p,∑j,|N0 p j|≤RN)
    (hNLocal:∀p,X.N p q≠0→∑j,|X.N p j-N0 p j|≤EN):
    ∑j,|defectMatrix X.eval q j|≤CM*EM+DM*RM+CN*EN+DN*RN:=by
  have hg:=actualOldUncutPhysicalMNGram432 steps step row hMf hMn hN cutC hNM gramBank
  exact actualOldCenteredFlatPhysicalDefect432 steps step row X q hg
    CM DM RM EM CN DN RN EN hCM hRM hEM hCN hRN hEN
    hMCol hMDiff hMFlat hMLocal hNCol hNDiff hNFlat hNLocal

end
end Step17Source.Occupied.Marked
