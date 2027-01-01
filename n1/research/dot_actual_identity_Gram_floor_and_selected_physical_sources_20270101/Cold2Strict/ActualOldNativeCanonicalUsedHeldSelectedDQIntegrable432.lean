import ActualOldNativeCanonicalHeldPredictorBorel432
import ActualOldNativeRawSelectedDQBorel432
import ActualOldNativeSameBorelSelectedDQIntegrable432
/-! Actual original used-held field and the historical raw predictor
on the same fixed measured chart state, with the positive filter
threshold chosen before all I,L,N.  No artificial sampled inverse,
frame or predictor is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualOldReverseRawTaggedPredictor432
open MeasureTheory
attribute [local instance] Classical.propDecidable
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB Seed RowIndex:Type}
  [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Seed][Fintype RowIndex]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (tag:Site M.val→FrameOrder)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) RowIndex)(W:Config M.val)(UF:Config N.val)
local notation "tree" => actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "IH" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r
    (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)):=Classical.decEq _
variable (used:Finset (ActualOldOrdinaryActiveCol432 N M step.L sites r
    (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)))
variable (unused:ActualOldOrdinaryActiveCol432 N M step.L sites r
    (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)(y:ℝ)
local notation "U" => fun x:used→ℝ=>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A W UF
    (Real.sqrt y)⁻¹ (actualHeldCompletion used x unused)

theorem actualOldNativeCanonicalUsedHeldSelectedDQIntegrable432
    (q:ActualOldDirectCol432 N)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ<1)(e:Link M.val)(color:Fin 3)
    (hF:0≤δF)(hf:δF≤actualOldNativeUniformDeltaF432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (μ:Measure (used→ℝ))[IsFiniteMeasure μ]:
    Integrable (fun x:used→ℝ=>if rawSiteOK432 G (U x) e.1∧
      rawSiteOK432 G (U x) (advance e.1 e.2)∧rawBondOK432 G (U x) a e
      then colorCoeff
        (deriv (actualOldNativeRawPredictorMatrixGerm432 (hNM:=hNM) T axialDecode member decode
           δF δQ Cn q a b hδQ.le e (U x)) 0*star (fundamental (rawPredictor432 G (U x) a b hδQ.le e))) color
      else 0) μ:=by
  have hf':δF≤actualOldNativeRawBorelUniformThreshold432:=hf
  have hI:=actualOldNativeSameBorelSelectedDQIntegrable432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn q a b e color hδQ hF hf' hmember μ U
    (actualOldNativeCanonicalUsedHeldBorel432 (hNM:=hNM) tag sites r A W UF used unused y)
  convert hI using 1
  funext x
  by_cases hk:rawSiteOK432 G (U x) e.1∧rawSiteOK432 G (U x) (advance e.1 e.2)∧rawBondOK432 G (U x) a e
  · simp only [if_pos hk]
    exact actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (U x) q a b hδQ.le e color hF hf' hk.1 hk.2.1 hk.2.2 hmember
  · simp [hk]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalUsedHeldSelectedDQIntegrable432
