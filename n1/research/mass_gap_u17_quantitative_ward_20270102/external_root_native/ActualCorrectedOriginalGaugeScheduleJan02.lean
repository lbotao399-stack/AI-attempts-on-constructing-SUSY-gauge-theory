import ActualExplicitClassicalGaugeCarrierJan02
import ActualOldNativeC3CommonBlockBeforeL432
import ActualOldNativeDivUniformDenomInvBound432
import ActualOldNativeCanonicalScheduledContourCoverRates432
import ActualHistoryUniformAdmissionAppend432

/-! Fresh actual gauge schedule: choose D first, then common
odd L paying actual finite before-L plateau constants and C3
block thresholds. Explicit receipt for the gauge-only physical
carrier; append the literal actual history and exact adjacent
scheduled rows, not an arbitrary rowChain. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open XuGap XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
open Set MeasureTheory

/-- Exact four-dimensional integer-lift exponential shell sum
for positive eta, evaluated by the geometric series. -/
def actualCorrectedLiftShellJan02 (eta : ℝ) : ℝ :=
  ((1 + Real.exp (-eta))/(1 - Real.exp (-eta)))^4

/-- Conservative fine *vector* curl coefficient at leading
stationary order, BEFORE L. All named inputs are the genuine
original scheduled row/actual contour constants. -/
def actualCorrectedBeforeLFinePlateauCapJan02
    (J K : ℕ) (κmin D : ℝ) : ℝ :=
  let row := actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let eta := actualOldNativeScheduledFiveRate432 J K κmin D
  let shell := actualCorrectedLiftShellJan02 eta
  let Kf := actualOldNativeScheduledMfCap432 J K κmin D
  let Kc := actualOldHistUniformEllCap432 K κmin
    (actualOldNativeScheduledOutEllRow432 J K κmin D)
  let E′ := Real.sqrt row.cdout + 36 * Kc * shell
  3 * (Real.pi/2) * 36 * Kf * shell * E′ / Real.sqrt row.cdfine

def actualCorrectedBeforeLFiniteCapJan02
    (Jmax : ℕ) (κmin D : ℝ) : ℝ :=
  1 + ∑ J ∈ Finset.range (Jmax+1),
      ∑ K ∈ Finset.range (Jmax+1),
        |actualCorrectedBeforeLFinePlateauCapJan02 J K κmin D|

/-- D from the original universal divisor theorem; L from the
original common-block odd-L theorem with extra L0 computed
AFTER D, before any fitting or physical candidate evaluation.
The actual coupling ratio bound Kt is a planned common positive
bound which the genuine delayed stage must verify. -/
structure ActualCorrectedOriginalGaugeScheduleJan02
    (Jmax : ℕ) (κmin δ Kt : ℝ) where
  D : ℝ
  Dpos : 0<D
  hDen : ∀ ε : ℤ, ε=1 ∨ ε= -1 → ∀ a : Fin 4, ∀ p : HistMomentum, ‖p‖≤6 →
    ‖(((ε:ℂ)*Complex.I*(∫ t in (0:ℝ)..1,
      Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D
  L : ℕ
  hOdd : L%2=1
  hL : 3≤L
  hBlock : ∀ J≤Jmax,
    actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2
  hFinePlateau : ∀ J K, J≤Jmax → K≤J →
    actualCorrectedBeforeLFinePlateauCapJan02 J K κmin D * Kt /
      (L:ℝ)^2 < δ/8

theorem actualCorrectedBeforeLFiniteCapDominatesJan02
    (J K Jmax : ℕ) (κmin D : ℝ) (hJ : J≤Jmax) (hK : K≤Jmax) :
    actualCorrectedBeforeLFinePlateauCapJan02 J K κmin D ≤
      actualCorrectedBeforeLFiniteCapJan02 Jmax κmin D := by
  classical
  have hinner : |actualCorrectedBeforeLFinePlateauCapJan02 J K κmin D| ≤
    ∑ k ∈ Finset.range (Jmax+1),
      |actualCorrectedBeforeLFinePlateauCapJan02 J k κmin D| :=
    Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have houter : (∑ k ∈ Finset.range (Jmax+1),
      |actualCorrectedBeforeLFinePlateauCapJan02 J k κmin D|) ≤
    ∑ j ∈ Finset.range (Jmax+1), ∑ k ∈ Finset.range (Jmax+1),
      |actualCorrectedBeforeLFinePlateauCapJan02 j k κmin D| :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (Finset.mem_range.mpr (by omega))
  unfold actualCorrectedBeforeLFiniteCapJan02
  linarith [le_abs_self (actualCorrectedBeforeLFinePlateauCapJan02 J K κmin D)]

/-- Construct D first from the original literal divisor theorem,
then choose a common odd L paying both actual original C3 block
threshold and the BEFORE-L finite fine default plateau. The
planned Kt is later a real coupling-slit receipt. -/
theorem actualCorrectedOriginalGaugeScheduleExistsJan02
    (Jmax : ℕ) (κmin δ Kt : ℝ) (hδ : 0<δ) (hKt : 0<Kt) :
    Nonempty (ActualCorrectedOriginalGaugeScheduleJan02 Jmax κmin δ Kt) := by
  obtain ⟨D,hD,hDen⟩ := actualOldNativeDivUniformDenomInvBound432
  let Cmax := actualCorrectedBeforeLFiniteCapJan02 Jmax κmin D
  obtain ⟨L0,hL0⟩ := exists_nat_gt (1+8*Kt*Cmax/δ)
  obtain ⟨L,hOdd,hL,hLarge,hBlock⟩ :=
    actualOldNativeC3CommonBlockOddExists432 Jmax κmin D L0
  have hLargeR : (L0:ℝ)≤(L:ℝ) := by exact_mod_cast hLarge
  have hLin : 8*Kt*Cmax/δ < (L:ℝ) := by linarith
  have hMul : 8*Kt*Cmax < (L:ℝ)*δ := (div_lt_iff₀ hδ).mp hLin
  have hLr : (1:ℝ)≤(L:ℝ) := by exact_mod_cast (show 1≤L by omega)
  have hSq : (L:ℝ)≤(L:ℝ)^2 := by nlinarith
  have hMulSq : (L:ℝ)*δ≤(L:ℝ)^2*δ :=
    mul_le_mul_of_nonneg_right hSq hδ.le
  refine ⟨⟨D,hD,hDen,L,hOdd,hL,hBlock,?_⟩⟩
  intro J K hJ hK
  have hcap := actualCorrectedBeforeLFiniteCapDominatesJan02 J K Jmax κmin D hJ
    (hK.trans hJ)
  have hh := mul_le_mul_of_nonneg_right hcap hKt.le
  have hp : 0<(L:ℝ)^2 := by positivity
  apply (div_lt_iff₀ hp).mpr
  dsimp [Cmax] at hMul hh
  nlinarith

/-- Adjacent original scheduled rows share sigma, cd and the
fine/output positive root literally. Complement data may differ. -/
theorem actualCorrectedScheduledRowAdjacentJan02
    (J K T : ℕ) (κmin D : ℝ) :
    ActualOldAdjacentMeasuredRow432
      (actualOldNativeC3CompleteScheduledRow432 J K κmin D)
      (actualOldNativeC3CompleteScheduledRow432 K T κmin D) := by
  exact ⟨rfl,rfl,rfl⟩

variable {Jmax : ℕ} {κmin δ Kt : ℝ}
variable (plan : ActualCorrectedOriginalGaugeScheduleJan02 Jmax κmin δ Kt)
variable {N M : ℕ+} {Read I : Type}
  [Fintype I] [Nonempty I] [DecidableEq I]

/-- Original physical gauge-only carrier has EXACT named
row equality, actual admitted whole history and same before-L
chosen schedule. This is stronger than its bare rowChain.
No claim a pre-existing arbitrary carrier has this receipt. -/
structure ActualCorrectedScheduledCarrierReceiptJan02
    (P : ActualExplicitClassicalGaugeCarrierJan02 N M Read I) where
  J : ℕ
  J_le : J≤Jmax
  hJ : 1≤J
  hAdmission : ActualHistUniformAdmission432 J P.template.common.gaugeHs
  hStepL : P.template.common.gaugeStep.L=plan.L
  hK : 4≤P.template.common.gaugeStep.J
  hJK : P.template.common.gaugeStep.J≤J
  hKJ : J≤P.template.common.gaugeStep.J+1
  hκ : ∀ s∈P.template.common.gaugeHs, κmin≤s.κ
  hκs : κmin≤P.template.common.gaugeStep.κ
  hRow : P.template.common.row=
    actualOldNativeC3CompleteScheduledRow432 J P.template.common.gaugeStep.J κmin plan.D

variable (P : ActualExplicitClassicalGaugeCarrierJan02 N M Read I)
variable (R : ActualCorrectedScheduledCarrierReceiptJan02 plan P)

/-- The original admission is extended on the literal current
stored step. The new current J is exactly its output J. -/
theorem actualCorrectedScheduledHistorySnocJan02 :
    ActualHistUniformAdmission432 P.template.common.gaugeStep.J
      (P.template.common.gaugeHs++[P.template.common.gaugeStep]) :=
  actualHistUniformAdmissionSnoc432 R.J _ _ R.hAdmission
    (by simpa [R.hStepL] using plan.hOdd) (by simpa [R.hStepL] using plan.hL) R.hK R.hJK R.hKJ

/-- Exact row-chain next certificate uses the original adjacent
row equality, not an external incoming/outgoing fit relation. -/
theorem actualCorrectedScheduledRowChainSnocJan02 (Knext : ℕ) :
    actualOldMeasuredRowChain432
      ((P.before.map ActualFlagshipBareRectStage432.row)++[P.template.common.row])
      (actualOldNativeC3CompleteScheduledRow432
        P.template.common.gaugeStep.J Knext κmin plan.D) := by
  apply actualOldMeasuredRowChain_append432 _ _ _ P.rowChain
  rw [R.hRow]
  exact actualCorrectedScheduledRowAdjacentJan02 R.J
    P.template.common.gaugeStep.J Knext κmin plan.D

/-- Actual finite physical gauge carrier append, preserving the
top row, true mesh family, prior C3 reentry and original before.
The next template must be constructed with the exact scheduled
row: hRow is then definitional, not a post-fit replacement. -/
def actualCorrectedScheduledCarrierAppendJan02
    {K : ℕ+}
    (meshes : ActualFlagshipBareRectangleMeshFamily432 P.template.common.gaugeStep)
    (next : ActualOldOrdinaryStationaryPhysicalTemplate M K Read
      (ActualOldMeasuredC3Key432 M) I)
    (hHist : next.common.gaugeHs=
      (P.appendStage meshes).map ActualFlagshipBareRectStage432.step)
    (hC3 : next.common.priorC3=
      actualFlagshipBareRectWilsonPrior3_432 P.topRow P.topMeshes (P.appendStage meshes))
    (hRow : next.common.row=actualOldNativeC3CompleteScheduledRow432
      P.template.common.gaugeStep.J next.common.gaugeStep.J κmin plan.D) :
    ActualExplicitClassicalGaugeCarrierJan02 M K Read I where
  topRow := P.topRow
  topMeshes := P.topMeshes
  before := P.appendStage meshes
  template := next
  history_eq := hHist
  priorC3_eq := hC3
  topRow_eq := by
    simp only [ActualExplicitClassicalGaugeCarrierJan02.appendStage,List.map_append,
      List.map_singleton,actualOldMeasuredRowChain_head432]
    exact P.topRow_eq
  rowChain := by
    rw [hRow]
    simp only [ActualExplicitClassicalGaugeCarrierJan02.appendStage,List.map_append,
      List.map_singleton]
    exact actualCorrectedScheduledRowChainSnocJan02 plan P R next.common.gaugeStep.J

/-- Bare top receipt from the actual empty original history;
the next physical template is generated with the scheduled row
before any fit. -/
def actualCorrectedScheduledTopReceiptJan02
    (P0 : ActualExplicitClassicalGaugeCarrierJan02 N M Read I)
    (J0 : ℕ) (hJmax : J0≤Jmax) (hJ0 : 1≤J0)
    (hEmpty : P0.before=[])
    (hL0 : P0.template.common.gaugeStep.L=plan.L)
    (hK0 : 4≤P0.template.common.gaugeStep.J)
    (hJK0 : P0.template.common.gaugeStep.J≤J0)
    (hKJ0 : J0≤P0.template.common.gaugeStep.J+1)
    (hκ0 : κmin≤P0.template.common.gaugeStep.κ)
    (hRow0 : P0.template.common.row=actualOldNativeC3CompleteScheduledRow432
      J0 P0.template.common.gaugeStep.J κmin plan.D) :
    ActualCorrectedScheduledCarrierReceiptJan02 plan P0 where
  J := J0
  J_le := hJmax
  hJ := hJ0
  hAdmission := by simp [P0.history_eq,hEmpty,ActualHistUniformAdmission432]
  hStepL := hL0
  hK := hK0
  hJK := hJK0
  hKJ := hKJ0
  hκ := by simp [P0.history_eq,hEmpty]
  hκs := hκ0
  hRow := hRow0

/-- Extend the actual scheduled receipt on the literal carrier
append. Every true stage's J decreases by at most one, so Jmax
and the original before-L threshold remain valid at all later
depths. The physical new fit is not a field of this gauge receipt. -/
def actualCorrectedScheduledAppendReceiptJan02
    {K : ℕ+}
    (meshes : ActualFlagshipBareRectangleMeshFamily432 P.template.common.gaugeStep)
    (next : ActualOldOrdinaryStationaryPhysicalTemplate M K Read
      (ActualOldMeasuredC3Key432 M) I)
    (hHist : next.common.gaugeHs=
      (P.appendStage meshes).map ActualFlagshipBareRectStage432.step)
    (hC3 : next.common.priorC3=
      actualFlagshipBareRectWilsonPrior3_432 P.topRow P.topMeshes (P.appendStage meshes))
    (hRow : next.common.row=actualOldNativeC3CompleteScheduledRow432
      P.template.common.gaugeStep.J next.common.gaugeStep.J κmin plan.D)
    (hNextL : next.common.gaugeStep.L=plan.L)
    (hNextK : 4≤next.common.gaugeStep.J)
    (hNextJK : next.common.gaugeStep.J≤P.template.common.gaugeStep.J)
    (hNextKJ : P.template.common.gaugeStep.J≤next.common.gaugeStep.J+1)
    (hNextκ : κmin≤next.common.gaugeStep.κ) :
    ActualCorrectedScheduledCarrierReceiptJan02 plan
      (actualCorrectedScheduledCarrierAppendJan02 plan P R meshes next hHist hC3 hRow) where
  J := P.template.common.gaugeStep.J
  J_le := R.hJK.trans R.J_le
  hJ := by have h:=R.hK; omega
  hAdmission := by
    change ActualHistUniformAdmission432 P.template.common.gaugeStep.J next.common.gaugeHs
    rw [hHist]
    simp only [ActualExplicitClassicalGaugeCarrierJan02.appendStage,List.map_append,
      List.map_singleton,←P.history_eq]
    exact actualCorrectedScheduledHistorySnocJan02 plan P R
  hStepL := hNextL
  hK := hNextK
  hJK := hNextJK
  hKJ := hNextKJ
  hκ := by
    change ∀ s∈next.common.gaugeHs, κmin≤s.κ
    rw [hHist]
    simp only [ActualExplicitClassicalGaugeCarrierJan02.appendStage,List.map_append,
      List.map_singleton,←P.history_eq,List.mem_append,List.mem_singleton]
    intro s hs
    rcases hs with h|rfl
    · exact R.hκ s h
    · exact R.hκs
  hκs := hNextκ
  hRow := hRow

end Step17Source.Occupied.Marked
