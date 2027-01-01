import ActualOldNativeCanonicalUsedHeldPhysicalDQBorel432
import ActualOldNativeCanonicalUsedHeldPhysicalIdentityGramEntryIntegrable432
import ActualOldNativeIdentityInputRowBankRebound432
import ActualOldNativePhysicalCurvatureCompact432
import ActualOldNativePhysicalRowReadSupport432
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
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativePathJetPrice851
open MeasureTheory
open XuGap.Sprint19 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
set_option quotPrecheck false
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



variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ<1)
local notation "Jmat"=>fun x:used→ℝ=>fun j:(Link M.val×Fin 3)=>fun q:ActualOldDirectCol432 N=>
      if rawSiteOK432 G (U x) j.1.1∧rawSiteOK432 G (U x) (advance j.1.1 j.1.2)∧rawBondOK432 G (U x) a j.1
      then actualOldDirectReferenceDQValue432 N (U x)
        (actualFirstSharedSiteBondRecord432 N M step.L step.J
          (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T (U x)) step.hL hNM j.1) j.2 q
      else 0

local notation "Fine"=>fun x:used→ℝ=>fun j:RegisteredFace N.val×Fin 3=>fun q:ActualOldDirectCol432 N=>
  actualNativeCurvatureJet (U x) j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) q.1 q.2 j.2


variable {H:Type}[DecidableEq H](h0:H)
variable (rowBank:(used→ℝ)→Rows (ActualOldDirectCol432 N) (ActualOldIdentityInputRow432 N M H))
variable (cd κ:ℝ)
local notation "Wsel"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "FineScale" => Real.sqrt (1/384:ℝ)*Real.sqrt cd
local notation "NoiseScale" => -Real.sqrt (1/384:ℝ)*Real.sqrt κ
include b hδQ in
theorem actualOldNativeCanonicalIdentitySelectedGramSubrowsIntegrable432
    (hF:0≤δF)(hf:δF≤actualOldNativeUniformDeltaF432)
    (hmember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hFineReg:∀x f c q,(rowBank x).L (h0,.inl (f,0,c)) q=FineScale*Fine x (f,c) q)
    (hNoiseReg:∀x e c q,(rowBank x).L (h0,.inr (e,c)) q=NoiseScale*Jmat x (e,c) q)
    (μ:Measure (used→ℝ))[IsFiniteMeasure μ](q q':ActualOldDirectCol432 N):
    Integrable (fun x=>
      (∑ j:RegisteredFace N.val×Fin 3,
        (Wsel).coeff (rowBank x) (h0,.inl (j.1,0,j.2)) q*(Wsel).coeff (rowBank x) (h0,.inl (j.1,0,j.2)) q')+
      (∑ j:Link M.val×Fin 3,
        (Wsel).coeff (rowBank x) (h0,.inr (j.1,j.2)) q*(Wsel).coeff (rowBank x) (h0,.inr (j.1,j.2)) q')) μ:=by
  by_cases hq:q∈(Wsel).active
  · by_cases hq':q'∈(Wsel).active
    · have hI:=actualOldNativeCanonicalUsedHeldPhysicalIdentityGramEntryIntegrable432 (hNM:=hNM) T axialDecode member decode
        δF δQ Cn tag sites r A W UF used unused y a b hδQ hF hf hmember μ q q' cd κ
      convert hI using 1
      funext x
      simp only [Windows.coeff,hq,hq',if_true,hFineReg,hNoiseReg,Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · apply Finset.sum_congr rfl
        intro j _
        ring
    · simp [Windows.coeff,hq']
  · simp [Windows.coeff,hq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalIdentitySelectedGramSubrowsIntegrable432
