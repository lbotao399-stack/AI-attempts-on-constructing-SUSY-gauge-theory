import Step05ActualFirstJointFrozenUsedRawMeasurable432
import OriginalActualRepairCompactAngle851
import OriginalActualRepairClippedField851

/-! Borel compact physical clipped relative link on the true
original angle branch. At the singular/zero/outside branch the
actual definition is identity, not a differentiability claim. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
 XuGap.ActualNativeCurvatureChord851 MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]

theorem actualFirstFundEntryBorel432 (u:Z→SU2)(hu:Measurable u)(i j:Fin 2):
    Measurable (fun z=>fundamental (u z) i j):=by
  have hF:Continuous fundamental:=by unfold fundamental XuGap.ActualSU2HaarU01.mat;fun_prop
  exact ((continuous_apply j).comp ((continuous_apply i).comp hF)).measurable.comp hu

theorem actualFirstCompactClipBorel432 (u:Z→SU2)(hu:Measurable u)(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>compactClip (u z) d0 χ):=by
  have h00:=actualFirstFundEntryBorel432 u hu 0 0
  have h01:=actualFirstFundEntryBorel432 u hu 0 1
  have ht:Measurable (fun z=>angle (u z)):=Real.continuous_arccos.measurable.comp (Complex.measurable_re.comp h00)
  have hc:Measurable (fun z=>chord (u z)):=by
    unfold chord traceReal
    apply Real.measurable_sqrt.comp
    exact measurable_const.sub (Complex.measurable_re.comp
      ((actualFirstFundEntryBorel432 u hu 0 0).add (actualFirstFundEntryBorel432 u hu 1 1)))
  have hcut:Measurable (fun z=>χ (chord (u z)^2/d0^2)):=hχ.comp ((hc.pow_const 2).div_const _)
  have hφ:=hcut.mul ht
  have hscale:Measurable (fun z=>angleScale (u z) (χ(chord (u z)^2/d0^2))):=
    (Real.continuous_sin.measurable.comp hφ).div (Real.continuous_sin.measurable.comp ht)
  have hd:MeasurableSet {z:Z|0<chord (u z)∧chord (u z)<2*d0∧d0<1}:=by
    exact (measurableSet_lt measurable_const hc).inter
      ((measurableSet_lt hc measurable_const).inter (by
        by_cases h:d0<1 <;> simp [h]))
  apply actualNativeSU2FromEntriesMeasurable432
  intro i j
  have hA:=Real.continuous_cos.measurable.comp hφ
  have hS:Measurable (fun z=>angleScale (u z) (χ(chord (u z)^2/d0^2))):=hscale
  have hB:=hS.mul (Complex.measurable_im.comp h00)
  have hC:=hS.mul (Complex.measurable_re.comp h01)
  have hD:=hS.mul (Complex.measurable_im.comp h01)
  have hQ:Measurable (fun z=>quat (Real.cos (χ(chord (u z)^2/d0^2)*angle (u z)))
      (angleScale (u z) (χ(chord (u z)^2/d0^2))*(fundamental (u z) 0 0).im)
      (angleScale (u z) (χ(chord (u z)^2/d0^2))*(fundamental (u z) 0 1).re)
      (angleScale (u z) (χ(chord (u z)^2/d0^2))*(fundamental (u z) 0 1).im) i j):=by
    fin_cases i <;> fin_cases j <;> simp only [quat,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Matrix.head_cons,Matrix.tail_cons,Matrix.empty_val] <;> fun_prop
  have he:∀z,fundamental (compactClip (u z) d0 χ) i j=
      if 0<chord (u z)∧chord (u z)<2*d0∧d0<1 then
        quat (Real.cos (χ(chord (u z)^2/d0^2)*angle (u z)))
          (angleScale (u z) (χ(chord (u z)^2/d0^2))*(fundamental (u z) 0 0).im)
          (angleScale (u z) (χ(chord (u z)^2/d0^2))*(fundamental (u z) 0 1).re)
          (angleScale (u z) (χ(chord (u z)^2/d0^2))*(fundamental (u z) 0 1).im) i j
      else fundamental (1:SU2) i j:=by
    intro z
    by_cases h:0<chord (u z)∧chord (u z)<2*d0∧d0<1
    · simp only [compactClip,dif_pos h,if_pos h,anglePath,unitQuat_fund]
    · simp [compactClip,h]
  simp_rw [he]
  exact Measurable.ite hd hQ measurable_const

end
end Step17Source.Occupied.Marked
