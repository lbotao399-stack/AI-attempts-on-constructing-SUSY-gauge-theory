import Step05ActualNativeA0AdmittedFullModes432
import ActualOldNativePotentialModes432
import Step05ActualNativeA0StationaryVectorPair432
import ActualOldUncutPhysicalMixedPairCoreUnified432

/-! Exact amplitude recovery from the genuine native finite DFT.
The stationary old physical lift has actual A0 Fourier amplitudes,
not fitted replacements, and the same color is preserved. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000
variable {N M:ℕ+}
local instance modeAmpN : NeZero N.val:=⟨N.ne_zero⟩
local instance modeAmpM : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeExactFieldAmplitude432(P:ℕ+)(A:HistAlias P.val→ℂ)(a:HistAlias P.val)
    [NeZero P.val]:
    actualOldNativeFieldAmp432 P (fun x=>∑b:HistAlias P.val,actualOldNativeDFT432 P b x*A b) a=A a:=by
  unfold actualOldNativeFieldAmp432
  have hsum:(∑x:Site P.val,(actualOldNativeDFT432 P a x)⁻¹*
      ∑b:HistAlias P.val,actualOldNativeDFT432 P b x*A b)=
      ∑b:HistAlias P.val,(∑x:Site P.val,star (actualOldNativeDFT432 P a x)*actualOldNativeDFT432 P b x)*A b:=by
    simp_rw [←actualOldNativeDFTConj432,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hsum]
  simp_rw [actualOldNativeDFTInner432]
  rw [Finset.sum_eq_single a]
  · simp only [if_pos rfl]
    have h:(P.val:ℂ)≠0:=by exact_mod_cast P.ne_zero
    field_simp <;> simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem rawTopNativeComplexA0AdmittedModeAmplitude432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (hNM:N.val=step.L*M.val)(B:Link M.val→Fin 3→ℂ)(a:HistAlias M.val)(l:HistAlias step.L)(i:Fin 4×Fin 3):
    actualOldNativeFinePotentialAmp432 step.L step.hL hNM
      (fun x j=>rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step B (x,j.1) j.2) a l i=
      actualA0AliasVector432 (actualOrdinaryBareDiagonalHistory432 steps) step
        (actualOldMeshP432 a) (fun j=>rawTopNativeCoarseFieldAmp432 B a j i.2) l i.1:=by
  let E:=actualOldNativeFineModeIndexEquiv432 step.L step.hL hNM
  let C:=fun al:HistAlias M.val×HistAlias step.L=>actualA0AliasVector432
    (actualOrdinaryBareDiagonalHistory432 steps) step (actualOldMeshP432 al.1)
    (fun j=>rawTopNativeCoarseFieldAmp432 B al.1 j i.2) al.2 i.1
  have hf:(fun x:Site N.val=>rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step B (x,i.1) i.2)=
      fun x=>∑m:HistAlias N.val,actualOldNativeDFT432 N m x*C (E.symm m):=by
    funext x
    rw [rawTopNativeComplexA0AdmittedFullModeRead432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd hNM]
    rw [←Equiv.sum_comp E]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro l _
    unfold actualOldNativeDFT432
    rw [actualOldNativeFineModeIndex432 step.L step.hL hNM hOdd']
    rfl
  unfold actualOldNativeFinePotentialAmp432
  rw [hf,rawTopNativeExactFieldAmplitude432]
  change C (E.symm (E (a,l)))=C (a,l)
  rw [E.symm_apply_apply]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexA0AdmittedModeAmplitude432
