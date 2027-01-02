import XuGap.SpinTurn
import XuGap.ActualPresectorChargeCut

/-! Evaluate the square of the Hermitian real charge on the
original domain and compare it with the same spectral compression. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1800000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

omit [CompleteSpace H] in
theorem homogeneous_zero {D : Submodule ℂ H} (A : Fin 2 → Module.End ℂ D)
    (h : ∀ i j, A i * A j + A j * A i = 0) (u : WeylPair) :
    spinEval u A * spinEval u A = 0 := by
  have hd (i) : A i * A i = 0 := by
    have e := h i i
    rw [←two_smul ℂ,smul_eq_zero] at e
    exact e.resolve_left (by norm_num)
  simp only [spinEval,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,hd,smul_zero,zero_add,add_zero]
  rw [smul_comm (u 1) (u 0),←smul_add,←smul_add,h,smul_zero,smul_zero]

theorem real_charge_square (u : WeylPair) (v : S.resolution.smooth) :
    ‖Z.coreQ u v + Z.coreBar u v‖^2 = ‖Z.coreQ u v‖^2 + ‖Z.coreBar u v‖^2 := by
  have h : Z.coreBar u * Z.coreBar u = 0 :=
    homogeneous_zero _ Z.fields.susy.bb _
  rw [norm_add_sq (𝕜:=ℂ),Z.core_pair,←Module.End.mul_apply,h,LinearMap.zero_apply,
    inner_zero_right]
  simp

theorem ray_cost (he : 0 ≤ e) (u : WeylPair) (x : H) :
    2 * (⟪x,S.rayMoment e u x⟫_ℂ).re =
      ‖Z.coreQ u (Z.energy.core he x) + Z.coreBar u (Z.energy.core he x)‖^2 := by
  have h := congrArg (fun T : H →L[ℂ] H => (⟪x,T x⟫_ℂ).re) (Z.spin_bracket u he)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,inner_add_right,inner_smul_right,Complex.add_re,
    Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at h
  have e₁ : ⟪x,Z.spinBandQ e u (Z.spinBandBar e u x)⟫_ℂ =
      ⟪Z.spinBandBar e u x,Z.spinBandBar e u x⟫_ℂ := by
    rw [←ContinuousLinearMap.adjoint_inner_left,Z.spin_adjoint]
  have e₂ : ⟪x,Z.spinBandBar e u (Z.spinBandQ e u x)⟫_ℂ =
      ⟪Z.spinBandQ e u x,Z.spinBandQ e u x⟫_ℂ := by
    rw [←ContinuousLinearMap.adjoint_inner_left,Z.bar_adjoint]
  have e₃ (y : H) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [e₁,e₂,e₃,e₃] at h
  rw [real_charge_square,h.symm,add_comm,(Z.spin_on u he x).1,(Z.spin_on u he x).2]
  rfl

theorem real_charge_cut (he : 0 ≤ e) (u : WeylPair) (v : S.resolution.smooth) :
    S.cut e ((Z.coreQ u v + Z.coreBar u v : S.resolution.smooth):H) =
      ((Z.coreQ u (Z.energy.core he v) + Z.coreBar u (Z.energy.core he v) :
        S.resolution.smooth):H) := by
  simp only [ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,
    actualPresectorQ_cut S _ Z.energy _ he,actualPresectorBar_cut S _ Z.energy _ he]

#print axioms XuGap.SelectedSector.homogeneous_zero
#print axioms XuGap.SelectedSector.real_charge_square
#print axioms XuGap.SelectedSector.ray_cost
#print axioms XuGap.SelectedSector.real_charge_cut
end XuGap.SelectedSector
