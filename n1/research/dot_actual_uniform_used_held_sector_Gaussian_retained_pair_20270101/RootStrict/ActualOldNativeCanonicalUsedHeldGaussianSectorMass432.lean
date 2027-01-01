import ActualOldNativeSelectedRealGaussian432

/-! Actual original used-held field and the historical raw predictor
on the same fixed measured chart state, with the positive filter
threshold chosen before all I,L,N.  No artificial sampled inverse,
frame or predictor is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalRowPriceBinding851
open Matrix MeasureTheory
open scoped BigOperators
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
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)
local notation "Q" => fun x:used→ℝ=>rawPredictor432 G (U x) a b hδ
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (χ:ℝ→ℝ)(aF aN:ℝ)(cut:ℕ)
local notation "Ubar" => centeredReplica (n:=N.val) step.L W
local notation "P" => fun sf sn (x:used→ℝ)=>actualOldNativeOriginalSectorProduct432 S step row v
  (U x) Ubar W (Q x) cut sf sn χ aF aN

variable (a0:ℝ)
local notation "w" => actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "μ" => actualOldNativeUsedSelectedRealGaussian432 w A used y a0

theorem actualOldNativeCanonicalUsedHeldGaussianSectorMass432
    (hF:0≤δF)(hf:δF≤actualOldNativeUniformDeltaF432)
    (hχ:Measurable χ)(hχrange:∀z:ℝ,0≤z→0≤χ z∧χ z≤1)
    (hC:((w).cov A).PosDef)(hy:0<y)(ha:0<a0):
    (∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),
      ∫x,P sf sn x∂μ)=1:=by
  letI : IsProbabilityMeasure μ:=actualOldNativeUsedSelectedRealGaussianProbability432
    w A used y a0 hC hy ha
  have h:Integrable (fun _:used→ℝ=>(1:ℝ)) μ:=integrable_const 1
  have hh:=actualOldNativeCanonicalUsedHeldSectorIntegral432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn tag sites r A W UF used unused y a b hδ S row v χ aF aN cut
    hF hf hχ hχrange μ (fun _=>1) h
  simpa using hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalUsedHeldGaussianSectorMass432
