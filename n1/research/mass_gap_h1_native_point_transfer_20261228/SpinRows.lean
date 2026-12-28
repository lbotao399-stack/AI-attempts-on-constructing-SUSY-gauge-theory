import D4Bridge.RowLocality
import D4Bridge.LocalRows
import XuGap.ActualShiftCoreAlgebra

/-! The translated real supercharge variation uses the same two arrays.
Its backward action carries the parity-dependent adjoint sign. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (F : ℕ → Module.End ℂ S.resolution.smooth) (R : OriginalRowModel S e he F)

omit [CompleteSpace H] in
theorem raw_multiple (c : ℂ) :
    ActualRawEq13 S e (fun i => c • F i) R.degree := by
  intro N
  obtain ⟨C,hC,h⟩ := raw_row e he F R N
  refine ⟨‖c‖*C,by positivity,fun i j k v => ?_⟩
  simp only [LinearMap.smul_apply,Submodule.coe_smul,map_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left (h i j k v) (norm_nonneg c)).trans_eq (by ring)

def spinRows (z : ℂ) (p : Bool) :
    OriginalRowModel S e he
      (actualOriginalScaledVariation S (fun i => (e i)⁻¹) (X.fields.susy.spin z) p F) :=
  actualOriginalRowModel_fromRawEq13 S e he _ (R.degree+1)
    (actualRawEq13_spinVariation X e he F R.degree (raw_row e he F R) z p)

theorem spin_shift_row (z : ℂ) (p : Bool) (x : Momentum) (i : ℕ) :
    shiftArray e (actualOriginalScaledVariation S (fun i => (e i)⁻¹)
      (X.fields.susy.spin z) p F) x i =
      (↑(Real.sqrt (e i)⁻¹) : ℂ) • gradedDiff (X.fields.susy.spin z) (shiftArray e F x i) p := by
  have aux (A : Module.End ℂ S.resolution.smooth) :
      gradedDiff (X.fields.susy.spin z) A p = gradedAction (X.fields.susy.spin z) p A := by
    cases p <;> rfl
  unfold shiftArray actualOriginalScaledVariation
  rw [aux,aux,actualShiftCore_gradedAny S _ _ (fun y => X.shift_spin y z)]
  simp only [JointSpectrum.shiftCore,mul_smul_comm,smul_mul_assoc]

theorem spin_locality (A G B : ℕ → Module.End ℂ S.resolution.smooth)
    (RA : OriginalRowModel S e he A) (RG : OriginalRowModel S e he G)
    (RB : OriginalRowModel S e he B)
    (hA : ∀ i (u v : S.resolution.smooth), ⟪(F i u:H),(v:H)⟫_ℂ = ⟪(u:H),(A i v:H)⟫_ℂ)
    (hB : ∀ i (u v : S.resolution.smooth), ⟪(G i u:H),(v:H)⟫_ℂ = ⟪(u:H),(B i v:H)⟫_ℂ)
    (x y : Momentum) (z : ℂ) (p : Bool)
    (loc : ∀ i, Commute (gradedDiff (X.fields.susy.spin z) (shiftArray e F y i) p)
      (shiftArray e G x i)) :
    Commute ((actualJointSpectrum U S e (fun i => (he i).le) he).shiftCore y (gradedDiff ((actualNativeSuperalgebra X e he U).spin z) ((actualRowRapid U S e he F R).linear _) p))
      ((actualJointSpectrum U S e (fun i => (he i).le) he).shiftCore x ((actualRowRapid U S e he G RG).linear _)) := by
  let V := actualOriginalScaledVariation S (fun i => (e i)⁻¹) (X.fields.susy.spin z) p
  let c : ℂ := if p then 1 else -1
  let D := spinRows X e he F R z p
  let E := spinRows X e he A RA z p
  let E' := actualOriginalRowModel_fromRawEq13 S e he _ E.degree (raw_multiple e he (V A) E c)
  have hadj := actualOriginalScaledVariation_formal S (fun i => (e i)⁻¹)
    (X.fields.susy.spin z) (X.fields.susy.spin_hermitian z) p F A hA
  rw [actualNativeSpin_variation X U e he F (V F) R D z p (fun _ => rfl)]
  have h := row_locality e U he (V F) D (fun i => c • V A i) G B E' RG RB hadj hB x y 1 (by
    intro i
    unfold V
    rw [spin_shift_row,one_smul,smul_mul_assoc,mul_smul_comm,(loc i).eq])
  dsimp only at h
  rw [one_smul] at h
  exact h

#print axioms XuGap.NativeSchwartz.raw_multiple
#print axioms XuGap.NativeSchwartz.spinRows
#print axioms XuGap.NativeSchwartz.spin_shift_row
#print axioms XuGap.NativeSchwartz.spin_locality
end XuGap.NativeSchwartz
