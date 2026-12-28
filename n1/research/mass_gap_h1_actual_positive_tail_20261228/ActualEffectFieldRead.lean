import XuGap.ActualFieldGraphEffect
import XuGap.PhysicalBand
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualEffect_left_compressed (Q : FieldGraph H) (t E C : ℝ) (hC : 0 ≤ C)
    (h : ‖compressed (T.cut E) (Q.effect t)‖≤C) :
    ‖T.cut E * Q.effect t‖≤Real.sqrt C := by
  let P := T.cut E
  let A := Q.effect t
  have hs : ContinuousLinearMap.adjoint A=A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,Q.effect_symm]
  have hP : ContinuousLinearMap.adjoint P=P := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,(T.cut_band E).hermitian]
  have hAP : ‖A*P‖≤Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have hb := Q.effect_square t (P v)
    have hh : (⟪P v,A (P v)⟫_ℂ).re ≤ C*‖v‖^2 := by
      rw [show ⟪P v,A (P v)⟫_ℂ=⟪v,P (A (P v))⟫_ℂ from (T.cut_band E).hermitian _ _]
      calc
        (⟪v,P (A (P v))⟫_ℂ).re ≤ ‖v‖*‖P (A (P v))‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖v‖*(C*‖v‖) := mul_le_mul_of_nonneg_left
          ((compressed P A).le_of_opNorm_le h v) (norm_nonneg _)
        _ = C*‖v‖^2 := by ring
    have hh' : ‖A (P v)‖^2 ≤ (Real.sqrt C*‖v‖)^2 := by
      rw [mul_pow,Real.sq_sqrt hC]
      exact hb.trans hh
    exact le_of_sq_le_sq hh' (by positivity)
  have heq : ContinuousLinearMap.adjoint (P*A)=A*P := by
    change ContinuousLinearMap.adjoint (P.comp A)=A.comp P
    rw [ContinuousLinearMap.adjoint_comp,hs,hP]
  change ‖P*A‖ ≤ _
  rw [← ContinuousLinearMap.adjoint.norm_map (P*A),heq]
  exact hAP

theorem actualEffect_field_read (F G : Module.End ℂ T.resolution.smooth)
    (h : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (t E C : ℝ) (ht : 0 < t) (hC : 0 ≤ C)
    (hsmall : ‖compressed (T.cut E) ((actualFieldGraph T.resolution.smooth F G T.resolution.dense h).effect t)‖≤C)
    (v : T.resolution.smooth) :
    ‖T.cut E (F v)‖≤ Real.sqrt C * ‖F v‖ + t*‖v‖ := by
  let Q := actualFieldGraph T.resolution.smooth F G T.resolution.dense h
  let P := T.cut E
  let A := Q.effect t
  have hP : ‖P‖ ≤ 1 := T.cost (energySymbol_bounded E) 1 (fun p => by
    simp only [energySymbol]; split <;> simp)
  have hPA := actualEffect_left_compressed T Q t E C hC hsmall
  have herr := Q.cut_error ht (actualFieldGraph_rel T.resolution.smooth F G T.resolution.dense h v)
  calc
    ‖P (F v)‖ ≤ ‖(P*A) (F v)‖ + ‖P (F v) - (P*A) (F v)‖ := by
      calc
        _ = ‖(P*A) (F v)+(P (F v)-(P*A) (F v))‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    _ ≤ Real.sqrt C * ‖F v‖ + t*‖v‖ := by
      apply add_le_add ((P*A).le_of_opNorm_le hPA _)
      rw [ContinuousLinearMap.mul_apply,← map_sub]
      exact ((P.le_of_opNorm_le hP _).trans_eq (one_mul _)).trans herr
#print axioms XuGap.actualEffect_left_compressed
#print axioms XuGap.actualEffect_field_read
end XuGap
