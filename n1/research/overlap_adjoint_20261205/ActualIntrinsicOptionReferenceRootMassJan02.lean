import ActualIntrinsicOptionReferenceAdmissionJan02
import ActualCompleteRepairHeldReadBound

/-! The actual finite intrinsic population and exterior
output basis are summed only AFTER their individual signed
coefficients are integrated in the one original reference.
A proof-only phase aligns these finite numbers, applies the
literal signed reference linearity and bounds the resulting
single original observer. No probability factor is assigned
to absent leaves, and no independent per-leaf draw. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualCompleteRepairHeldReadBound
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m:ℕ}{S A B T I J C Aux G X Label Out:Type*}
 [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
 [Fintype I][Fintype J][Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
 [Fintype G][Nonempty G][Fintype X][Fintype Out][LinearOrder Out][Fintype Label]
variable (U:S→Config n)(treeW:Site m→T→ℝ)(treeUnit:∀s,∑t:T,treeW s t=1)
variable (x:S)(len:C→ℕ)
local notation "Sample"=>ActualOldReverseWholeRawSample432 m A B T I J
local notation "Ext"=>CoeffExt (Out:=Out)
local notation "D"=>actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)
variable (compile:Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Option Ext)
local notation "Q"=>Label×Finset Out
local notation "F" q=>actualIntrinsicOptionObserverJan02 len compile q.1 q.2
local notation "v" q=>actualIntrinsicOriginalLocalAuxOptionCoeffJan02 U treeW treeUnit x len compile q.1 q.2

/-- Phase depends only on the *final signed coefficient*,
not on a physical sample or on a numeric path selection. -/
def actualReferenceAlignmentPhaseJan02(z:ℂ):ℂ:=
  if z=0 then 0 else (‖z‖:ℂ)/z

theorem actualReferenceAlignmentPhase_normJan02(z:ℂ):
    ‖actualReferenceAlignmentPhaseJan02 z‖≤1:=by
  by_cases hz:z=0
  · simp [actualReferenceAlignmentPhaseJan02,hz]
  · simp [actualReferenceAlignmentPhaseJan02,hz,norm_div,div_self (norm_ne_zero_iff.mpr hz)]

theorem actualReferenceAlignmentPhase_mulJan02(z:ℂ):
    actualReferenceAlignmentPhaseJan02 z*z=(‖z‖:ℂ):=by
  by_cases hz:z=0
  · simp [actualReferenceAlignmentPhaseJan02,hz]
  · simp [actualReferenceAlignmentPhaseJan02,hz,div_mul_cancel₀ _ hz]

/-- Weighted finite coefficient mass of the actual reference
compiler. Use w(l,o)=0 when the actual held support misses
the root, and otherwise exp(Acover*n_b(X_l))*rho^|o|.
The input pointwise majorant is the full positive rooted
population estimate on the SAME sample, not per-leaf bounds
summed over independently optimized samples. -/
theorem actualIntrinsicOriginalReferenceRootMassJan02
    (treePositive:∀s t,0≤treeW s t)(hl:∀c,cycleTotal (len c)≠0)
    (w:Q→ℝ)(hw:∀q,0≤w q)
    (hB:∀q:Q,ActualIntrinsicOptionJointBorelJan02 len compile q.1 q.2)
    (M:Q→ℝ)(hM:∀q,0≤M q)
    (hCap:∀q:Q,ActualIntrinsicOptionPointCapJan02 len compile q.1 q.2 (M q))
    (R:ℝ)
    (hRoot:∀s c a g p,(∑q:Q,w q*‖F q s c a g p‖)≤R):
    (∑q:Q,w q*‖v q‖)≤R:=by
  classical
  let α:Q→ℂ:=fun q=>(w q:ℂ)*actualReferenceAlignmentPhaseJan02 (v q)
  let H:Q→Sample→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len:=
    fun q s c a g p=>α q*F q s c a g p
  have hα:∀q,‖α q‖≤w q:=by
    intro q
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw q)]
    exact (mul_le_mul_of_nonneg_left (actualReferenceAlignmentPhase_normJan02 _) (hw q)).trans_eq (mul_one _)
  have hH:∀q s,AuxIntegrable len (H q s):=by
    intro q s
    have hf:=actualIntrinsicOptionAuxIntegrableJan02 len compile q.1 q.2 (hB q) (M q) (hCap q) s
    constructor
    · intro c a g
      exact (hf.1 c a g).const_mul (α q)
    · intro c a
      simpa only [H,integral_const_mul] using (hf.2 c a).const_mul (α q)
  have hAdm:∀q,D.Adm (fun s=>repairAuxRead len (H q s)):=by
    intro q
    have hf:=actualIntrinsicOptionOriginalReferenceAdmittedJan02 U treeW treeUnit len compile q.1 q.2
      hl (hB q) (M q) (hM q) (hCap q)
    change ∀tag,Integrable (fun V:(I⊕J)→SU2=>repairAuxRead len (H q (tag,V)))
      (Measure.pi fun _ : (I⊕J)=>gaugeHaar)
    change ∀tag,Integrable (fun V:(I⊕J)→SU2=>repairAuxRead len (F q (tag,V)))
      (Measure.pi fun _ : (I⊕J)=>gaugeHaar) at hf
    intro tag
    simpa only [H,repair_aux_const_mul] using (hf tag).const_mul (α q)
  have hRead:=complete_repair_signed_finite_sum D len H hH hAdm x
  have hEach:∀q,completeRepairRead D len (H q) x=(w q*‖v q‖:ℝ):=by
    intro q
    have he:=complete_repair_signed_const_mul D len (F q) (α q) x
    have hv:completeRepairRead D len (F q) x=v q:=rfl
    calc
      _=α q*v q:=by rw [←hv]; exact he
      _=(w q*‖v q‖:ℝ):=by
        change (w q:ℂ)*actualReferenceAlignmentPhaseJan02 (v q)*v q=_
        rw [mul_assoc,actualReferenceAlignmentPhase_mulJan02,Complex.ofReal_mul]
  have hPosS:∀z a,0≤D.s x (D.U x) z a:=by
    intro z a
    exact actualOldUniformReferenceNonneg432 A a
  have hPosB:∀i e j,0≤D.b x (D.U x) i e j:=by
    intro i e j
    exact actualOldUniformReferenceNonneg432 B j
  have hPosT:∀i j k,0≤D.t x (D.U x) i j k:=by
    intro i j k
    exact actualOldWholeTreeWeightNonneg432 (Equiv.refl _) treeW treePositive k
  have hNorm:=actual_complete_repair_read_bound D (by norm_num) x hPosS hPosB hPosT len hl
    (fun s c a g p=>∑q,H q s c a g p) R (by
      intro s c a g p
      calc
        _≤∑q,‖H q s c a g p‖:=norm_sum_le _ _
        _≤∑q,w q*‖F q s c a g p‖:=Finset.sum_le_sum (fun q _=>by
          rw [H,norm_mul]
          exact mul_le_mul_of_nonneg_right (hα q) (norm_nonneg _))
        _≤R:=hRoot s c a g p)
  rw [hRead] at hNorm
  simp_rw [hEach,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hNorm
  exact (le_abs_self _).trans hNorm

end
end Step17Source.Occupied.Marked
