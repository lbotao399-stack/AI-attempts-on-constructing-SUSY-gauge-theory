import ActualOldNativeJoinedDensityReal432
import ActualOldNativeOriginalJoinedDensityUsed432
namespace XuGap
open Matrix MeasureTheory
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeJoinedDensityRealNormCast432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(b:ℝ)(hb:0<b)(z:I→ℝ):
    (‖MagneticGrid.originalJoinedDensity944 Q (b:ℂ) z‖:ℂ)=MagneticGrid.originalJoinedDensity944 Q (b:ℂ) z:=by
  rw [actualOldNativeJoinedDensityReal432 Q hQ b hb z,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.exp_pos _).le (originalGaussianPartitionPositive944 _ (hQ.smul hb)).le)]
theorem actualOldNativeJoinedDensityUsedNormSlice432
    (C:Matrix I I ℝ)(hC:C.PosDef)(S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(z:S→ℝ):
    let e:({i:I // i∈S}⊕{i:I // i∉S})≃I:=Equiv.sumCompl (fun i:I=>i∈S)
    let D:=C.submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    let cFull:=(‖β‖/β.re)^((Fintype.card I:ℝ)/2)
    let cUsed:=(‖β‖/β.re)^((Fintype.card S:ℝ)/2)
    (∫u:{i:I // i∉S}→ℝ,‖MagneticGrid.originalJoinedDensity944 (y⁻¹•C⁻¹) β ((Sum.elim z u)∘e.symm)‖)=
      (cFull/cUsed)*‖MagneticGrid.originalJoinedDensity944 (y⁻¹•D⁻¹) β z‖:=by
  intro e D cFull cUsed
  have hQ:(y⁻¹•C⁻¹).PosDef:=hC.inv.smul (inv_pos.2 hy)
  have hD:D.PosDef:=hC.submatrix Subtype.val_injective
  have hP:(y⁻¹•D⁻¹).PosDef:=hD.inv.smul (inv_pos.2 hy)
  have hβr:0<(β.re:ℂ).re:=by simpa using hβ
  have hCast:(∫u:{i:I // i∉S}→ℝ,‖MagneticGrid.originalJoinedDensity944 (y⁻¹•C⁻¹) (β.re:ℂ)
          ((Sum.elim z u)∘e.symm)‖)=‖MagneticGrid.originalJoinedDensity944 (y⁻¹•D⁻¹) (β.re:ℂ) z‖:=by
    apply Complex.ofReal_injective
    rw [←integral_complex_ofReal]
    simp_rw [actualOldNativeJoinedDensityRealNormCast432 (y⁻¹•C⁻¹) hQ β.re hβ]
    rw [actualOldNativeOriginalJoinedDensityUsed432 C hC S y hy (β.re:ℂ) hβr z,
      actualOldNativeJoinedDensityRealNormCast432 (y⁻¹•D⁻¹) hP β.re hβ]
  have hc:0<cUsed:=Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr (fun h=>by simp [h] at hβ)) hβ) _
  simp_rw [actualOldNativeJoinedDensityNormRatio432 (y⁻¹•C⁻¹) hQ β hβ]
  rw [integral_const_mul,hCast,actualOldNativeJoinedDensityNormRatio432 (y⁻¹•D⁻¹) hP β hβ]
  change cFull*_=cFull/cUsed*(cUsed*_)
  field_simp
end
end XuGap
#print axioms XuGap.actualOldNativeJoinedDensityRealNormCast432
#print axioms XuGap.actualOldNativeJoinedDensityUsedNormSlice432
