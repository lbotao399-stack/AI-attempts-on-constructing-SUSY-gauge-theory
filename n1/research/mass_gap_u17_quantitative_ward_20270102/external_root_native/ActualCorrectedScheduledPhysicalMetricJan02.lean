import ActualCorrectedOriginalGaugeScheduleJan02
import ActualOldAdmittedPhysicalMeshGramBank432
import ActualOldNativeMfUniformFourierReceipt432
import ActualOldNativeMnUniformFourierReceipt432
import ActualOldNativeScheduledNFourierReceipt432
import ActualOldNativeCanonicalScheduledContourCoverRates432
import ActualOldNativeEllFourierReceipt432

/-! Actual original scheduled physical uncut M/N and linear
transfer receipts from the admitted fresh carrier. No supplied
generic metric/Gram bank. Calls the existing original unified
native Fourier/mesh bank theorems on the literal actual row.
Source-only cross-branch candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {Jmax : ℕ} {κmin δ Kt : ℝ}
variable (plan : ActualCorrectedOriginalGaugeScheduleJan02 Jmax κmin δ Kt)
variable {N M : ℕ+} {Read I : Type}
  [Fintype I] [Nonempty I] [DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable (P : ActualExplicitClassicalGaugeCarrierJan02 N M Read I)
variable (R : ActualCorrectedScheduledCarrierReceiptJan02 plan P)
variable (hmin : 0<κmin)
local notation "steps" => P.template.common.gaugeHs
local notation "step" => P.template.common.gaugeStep
local notation "row" => P.template.common.row
local notation "S" => actualOldDiagonalHistory432 steps
local notation "σ" => actualOldNativeC3StageSigma432 R.J κmin plan.D
local notation "σ'" => actualOldNativeC3StageSigma432 step.J κmin plan.D
local notation "γ" => actualOldNativeC3ScheduledGamma432 R.J step.J κmin plan.D
local notation "B0" => actualOldNativeC3ScheduledRootBounds432 R.J step.J κmin plan.D

private theorem actualCorrectedScheduleOddJan02 : step.L%2=1 := by
  simpa [R.hStepL] using plan.hOdd
private theorem actualCorrectedScheduleLengthJan02 : 3≤step.L := by
  simpa [R.hStepL] using plan.hL
private theorem actualCorrectedScheduleBlockJan02 :
    actualOldNativeC3BlockSquareThreshold432 R.J κmin plan.D≤(step.L:ℝ)^2 := by
  simpa [R.hStepL] using plan.hBlock R.J R.J_le

/-- Literal actual same-history mixed Fourier receipt, using
the exact centered residue and actual scheduled row. -/
def actualCorrectedScheduledMfFourierJan02 (r : MidResidue step.L) :
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))) := by
  rw [R.hRow]
  exact actualOldNativeMfUniformFourierReceipt432 R.J steps step
    R.hAdmission R.hJ (actualCorrectedScheduleOddJan02 plan P R)
    (actualCorrectedScheduleLengthJan02 plan P R) R.hK R.hJK R.hKJ
    κmin σ σ' γ hmin R.hκ R.hκs
    (actualOldNativeC3StageSigmaPositive432 R.J κmin plan.D).le
    (actualOldNativeC3StageSigmaPositive432 step.J κmin plan.D).le B0
    (actualCenteredMidResidue step.L r)
    (actualOldCenteredMidResidueAbs432 step.L step.hL r)

def actualCorrectedScheduledMnFourierJan02 :
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMn S step row)) := by
  rw [R.hRow]
  exact actualOldNativeMnUniformFourierReceipt432 R.J steps step
    R.hAdmission R.hJ (actualCorrectedScheduleOddJan02 plan P R)
    (actualCorrectedScheduleLengthJan02 plan P R) R.hK R.hJK R.hKJ
    κmin σ σ' γ hmin R.hκ R.hκs
    (actualOldNativeC3StageSigmaPositive432 step.J κmin plan.D).le B0

def actualCorrectedScheduledNFourierJan02 :
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryN S step row)) := by
  rw [R.hRow]
  exact actualOldNativeScheduledNFourierReceipt432 R.J steps step
    R.hAdmission R.hJ (actualCorrectedScheduleOddJan02 plan P R)
    (actualCorrectedScheduleLengthJan02 plan P R) R.hK R.hJK R.hKJ
    κmin hmin R.hκ R.hκs plan.D plan.Dpos.le plan.hDen
    (actualCorrectedScheduleBlockJan02 plan P R)

/-- The true incoming and appended outgoing ell Fourier
receipts, on the same named current row, not a different
stored symbol. The appended history is literally steps++[step]. -/
def actualCorrectedScheduledFineEllFourierJan02 :
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol S row.σfine row.cdfine row.fineRoot)) := by
  rw [R.hRow]
  exact actualOldNativeEllFourierReceipt432 R.J steps R.hAdmission R.hJ κmin hmin R.hκ
    (actualOldNativeC3CompleteScheduledRow432 R.J step.J κmin plan.D)
    (actualOldHistAdjacentRowFineChoice432 R.J step.J κmin σ σ' γ B0 hmin
      (actualOldNativeC3StageSigmaPositive432 R.J κmin plan.D).le)

def actualCorrectedScheduledCoarseEllFourierJan02 :
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot)) := by
  have hAO := actualCorrectedScheduledHistorySnocJan02 plan P R
  have hκO : ∀ s∈steps++[step],κmin≤s.κ := by
    intro s hs
    rw [List.mem_append,List.mem_singleton] at hs
    rcases hs with h|rfl
    · exact R.hκ s h
    · exact R.hκs
  have hK1 : 1≤step.J := by have h:=R.hK; omega
  rw [R.hRow]
  let next := actualOldNativeScheduledOutEllRow432 R.J step.J κmin plan.D
  change ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
    (actualEllSymbol (actualOrdinaryPoleStep S step) next.σfine next.cdfine next.fineRoot))
  rw [←actualOldNativeHistorySnoc432]
  exact actualOldNativeEllFourierReceipt432 step.J (steps++[step]) hAO hK1 κmin hmin hκO
    next (actualOldHistAdjacentRowFineChoice432 step.J step.J κmin σ' σ' γ B0 hmin
      (actualOldNativeC3StageSigmaPositive432 step.J κmin plan.D).le)

/-- The actual finite periodic mesh is the original physical
centered mesh, no external real-symbol bank. C3 spectral/factor
source uses the SAME planned D,L and actual admitted row. -/
def actualCorrectedScheduledC3MeshJan02 (a : HistAlias M.val) :
    ActualOldC3MeshSpectral432 steps step row (actualOldMeshP432 a) := by
  rw [R.hRow]
  let p := actualOldMeshP432 a
  have hp := actualOldMeshPFundamental432 a
  have hOdd := actualCorrectedScheduleOddJan02 plan P R
  have hL := actualCorrectedScheduleLengthJan02 plan P R
  have hPos := actualOldNativeC3ScheduledPositive432 R.J steps step
    R.hAdmission R.hJ hOdd hL R.hK R.hJK R.hKJ κmin hmin
    R.hκ R.hκs plan.D plan.Dpos.le plan.hDen
    (actualCorrectedScheduleBlockJan02 plan P R) p hp
  have hs : 0≤σ := (actualOldNativeC3StageSigmaPositive432 R.J κmin plan.D).le
  have hs' : 0≤σ' := (actualOldNativeC3StageSigmaPositive432 step.J κmin plan.D).le
  let w := actualOldNativeFstarUniformWidth432 R.J step.J κmin σ σ'
  have hw : 0<w := (actualOldNativeC3UniformCell432 R.J steps step
    R.hAdmission R.hJ hOdd hL R.hK R.hJK R.hKJ
    κmin σ σ' γ hmin R.hκ R.hκs hs hs' B0).1
  have hpw : p ∈ actualHistoryComplexBox432 w :=
    fun i => ⟨(hp i).2.trans_lt (by linarith), by simp [(hp i).1,hw]⟩
  have hF := actualOldNativeC3UniformLiteralFactor432 R.J steps step
    R.hAdmission R.hJ hOdd hL R.hK R.hJK R.hKJ
    κmin σ σ' γ hmin R.hκ R.hκs hs hs' B0 p hpw
  exact ⟨actualHistC3HermitianReal432
      (actualOrdinaryFstar S step
        (actualOldNativeC3CompleteScheduledRow432 R.J step.J κmin plan.D))
      γ p (fun i => (hp i).1),
    hPos.1,hPos.2.1,hPos.2.2.1,hF⟩

def actualCorrectedScheduledPhysicalMeshGramBankJan02 (a : HistAlias M.val) :
    ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a) := by
  have hC := actualCorrectedScheduledC3MeshJan02 plan P R hmin a
  rw [R.hRow] at hC ⊢
  exact actualOldAdmittedPhysicalMeshGramBank432 R.J steps step R.hAdmission
    (actualCorrectedScheduleOddJan02 plan P R) (actualCorrectedScheduleLengthJan02 plan P R)
    R.hK R.hJK R.hKJ κmin σ σ' γ hmin R.hκ R.hκs
    (actualOldNativeC3StageSigmaPositive432 R.J κmin plan.D).le
    (actualOldNativeC3StageSigmaPositive432 step.J κmin plan.D).le B0 a hC

def actualCorrectedScheduledPhysicalMeshLinearBankJan02 (a : HistAlias M.val) :
    ActualOldMeshLinearTransferInputs432 steps step row a := by
  rw [R.hRow]
  exact actualOldAdmittedPhysicalMeshLinearBank432 R.J steps step R.hAdmission
    (actualCorrectedScheduleOddJan02 plan P R) (actualCorrectedScheduleLengthJan02 plan P R)
    R.hK R.hJK R.hKJ κmin σ σ' γ hmin R.hκ R.hκs
    (actualOldNativeC3StageSigmaPositive432 R.J κmin plan.D).le
    (actualOldNativeC3StageSigmaPositive432 step.J κmin plan.D).le B0 a

/-- Actual whole real physical finite-mesh M^T M+N^T N=1 on
the literal original selected gauge history and row. This is
not an assumed matrix Gram input. -/
theorem actualCorrectedScheduledPhysicalMNGramJan02 :
    let L0 := actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0 := actualOldUncutFlatN432 (M:=M) steps step row
    L0.transpose*L0+K0.transpose*K0=1 :=
  actualOldUncutPhysicalMNGram432 (N:=N) (M:=M) steps step row
    (actualCorrectedScheduledMfFourierJan02 plan P R hmin)
    (actualCorrectedScheduledMnFourierJan02 plan P R hmin)
    (actualCorrectedScheduledNFourierJan02 plan P R hmin)
    P.template.common.hNM
    (actualCorrectedScheduledPhysicalMeshGramBankJan02 plan P R hmin)

/-- Native complete physical centered linear-mode transfer
for arbitrary finite actual fine and coarse modal vectors and
actual rooted noise gamma. This invokes the original same
physical mesh proof with the concrete admitted linear bank. -/
def actualCorrectedScheduledPhysicalModeTransferJan02
    (A : HistAlias M.val → HistAlias step.L → Fin 4 × Fin 3 → ℂ)
    (B : HistAlias M.val → Fin 4 × Fin 3 → ℂ)
    (g : HistAlias M.val → Fin 3 → ℂ) :=
  actualOldCompleteCenteredModeTransfer432 (N:=N) (M:=M) steps step row
    (actualCorrectedScheduledMfFourierJan02 plan P R hmin)
    (actualCorrectedScheduledMnFourierJan02 plan P R hmin)
    P.template.common.hNM (actualCorrectedScheduleOddJan02 plan P R)
    (hmin.trans_le R.hκs)
    (actualCorrectedScheduledPhysicalMeshLinearBankJan02 plan P R hmin) A B g

/-- Literal original actual five-row weighted coefficient cap
for this admitted schedule. R.hRow identifies the result's
computed row with the actual carrier's current row. -/
def actualCorrectedScheduledFiveRowCapJan02 :=
  actualOldNativeCanonicalScheduledContourCoverRates432 R.J steps step
    R.hAdmission R.hJ (actualCorrectedScheduleOddJan02 plan P R)
    (actualCorrectedScheduleLengthJan02 plan P R) R.hK R.hJK R.hKJ
    κmin hmin R.hκ R.hκs plan.D plan.Dpos.le plan.hDen
    (actualCorrectedScheduleBlockJan02 plan P R)

end Step17Source.Occupied.Marked
