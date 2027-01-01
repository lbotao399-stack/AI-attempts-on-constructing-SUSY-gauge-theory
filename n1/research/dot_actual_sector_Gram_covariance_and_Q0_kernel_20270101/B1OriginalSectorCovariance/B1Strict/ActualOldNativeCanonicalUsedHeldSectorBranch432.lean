import ActualOldNativeCanonicalUsedHeldGaussianSectorMass432
namespace Step17Source.Occupied.Marked
noncomputable section
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalRowPriceBinding851
open Matrix MeasureTheory
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance b1BranchN17 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1BranchM17 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1BranchMetric17 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB Seed RowIndex:Type}
  [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Seed][Fintype RowIndex]
local instance b1BranchNonempty17 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (tag:Site M.val→FrameOrder)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) RowIndex)(W:Config M.val)(UF:Config N.val)
local notation "tree" => actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "IH" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local instance b1BranchActive17 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r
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

/-- For the SAME fixed original used-held branch: if any actual raw
held input has nonzero sector factor, the supplied actual physical
covariance proof can use that witness without Gaussian probability.
If there is no witness, the original factor annihilates every
integrand pointwise, independently of covariance/measure. -/
theorem actualOldNativeCanonicalUsedHeldSectorBranch432
    (sf:Finset (RegisteredFace N.val))(sn:Finset (RegisteredBond M.val))
    (hy:0<y)(ha:0<a0)
    (hWitness:∀x:used→ℝ,P sf sn x≠0→((w).cov A).PosDef):
    ((∃x:used→ℝ,P sf sn x≠0)∧((w).cov A).PosDef∧IsProbabilityMeasure μ)∨
    ((∀x:used→ℝ,P sf sn x=0)∧
      (∀F:(used→ℝ)→ℝ,∀x,F x*P sf sn x=0)∧
      ∀ν:Measure (used→ℝ),∀F:(used→ℝ)→ℝ,(∫x,F x*P sf sn x∂ν)=0):=by
  classical
  by_cases h:∃x:used→ℝ,P sf sn x≠0
  · obtain ⟨x,hx⟩:=h
    have hC:=hWitness x hx
    exact Or.inl ⟨⟨x,hx⟩,hC,actualOldNativeUsedSelectedRealGaussianProbability432 w A used y a0 hC hy ha⟩
  · have hz:∀x:used→ℝ,P sf sn x=0:=fun x=>not_ne_iff.mp (fun hx=>h ⟨x,hx⟩)
    have hprod:∀F:(used→ℝ)→ℝ,∀x,F x*P sf sn x=0:=by intro F x;rw [hz,mul_zero]
    refine Or.inr ⟨hz,hprod,?_⟩
    intro ν F
    simp only [hprod,integral_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalUsedHeldSectorBranch432
