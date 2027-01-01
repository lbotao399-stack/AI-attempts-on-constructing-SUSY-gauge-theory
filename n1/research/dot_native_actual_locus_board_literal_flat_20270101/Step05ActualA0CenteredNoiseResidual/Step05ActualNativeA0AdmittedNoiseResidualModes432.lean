import Step05ActualNativeA0AdmittedModeAmp432
import Step05ActualNativeJointBondModeRead432

/-! The literal actual stationary A0 native bond residual, with
zero centered-frame representative as in the original emitter.
No independent stationary-fit amplitude. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance noiseResidN : NeZero N.val:=⟨N.ne_zero⟩
local instance noiseResidM : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeA0AdmittedNoiseResidualModes432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (hNM:N.val=step.L*M.val)(B:Link M.val→Fin 3→ℂ)(e:Link M.val)(c:Fin 3):
    rawTopNativeJointComplexBond432 (hNM:=hNM) step
      (rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step B) (fun _ _=>0) e c-B e c=
      ∑a:HistAlias M.val,actualOldNativeDFT432 M a e.1*
        actualA0CoarseResidual432 (actualOrdinaryBareDiagonalHistory432 steps) step (actualOldMeshP432 a)
          (fun j=>rawTopNativeCoarseFieldAmp432 B a j c) e.2:=by
  rw [rawTopNativeJointBondModeRead432 step hNM hOdd',rawTopNativeCoarseFieldExpansion432 B e c]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold rawTopNativeJointBondModeAmp432 actualA0CoarseResidual432
  simp_rw [rawTopNativeComplexA0AdmittedModeAmplitude432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd hNM]
  have h0:actualOldNativeFieldAmp432 M (fun _=>0) a=0:=by simp [actualOldNativeFieldAmp432]
  rw [h0,mul_zero,sub_zero,mul_sub]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedNoiseResidualModes432
