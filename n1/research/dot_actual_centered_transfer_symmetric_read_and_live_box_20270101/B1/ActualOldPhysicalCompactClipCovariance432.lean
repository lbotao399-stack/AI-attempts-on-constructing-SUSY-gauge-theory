import OriginalActualRepairClippedField851
import ActualOldRawCanonicalSignedPatchFaceChord432

/-! The literal Repair(1) compact SU2 radial clip, including
its original chart default. Exact inverse and conjugation;
no derivative of a hard repair branch. Source-only. -/
namespace XuGap.ActualRepairCompactAngle851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeQuaternionChord851 ActualRepairPathCompatibility851
open scoped Matrix BigOperators
noncomputable section

theorem actualOldAnglePathAffineMatrix432(u:SU2)(t:ℝ)
    (h0:0<angle u)(hpi:angle u<Real.pi):
    fundamental (anglePath u t h0 hpi)=
      (Real.cos(t*angle u):ℂ) • (1:Mat2)+
      (angleScale u t:ℂ) • (fundamental u-((fundamental u 0 0).re:ℂ) • (1:Mat2)):=by
  unfold anglePath
  rw [unitQuat_fund]
  rw [fundamental_form u]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quat,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im] <;> ring

/-- Real scalar part recovers the actual physical chord squared.
Use the actual native group conjugation/inverse chord theorem. -/
theorem actualOldAngleScalarConj432(g u:SU2):
    (fundamental (g*u*g⁻¹) 0 0).re=(fundamental u 0 0).re:=by
  have h:=congrArg (fun r:ℝ=>r^2) (chordConj u g)
  rw [chord_sq,chord_sq] at h
  linarith

theorem actualOldAngleScalarInv432(u:SU2):
    (fundamental u⁻¹ 0 0).re=(fundamental u 0 0).re:=by
  have h:=congrArg (fun r:ℝ=>r^2) (chordInv u)
  rw [chord_sq,chord_sq] at h
  linarith

theorem actualOldAnglePathConj432(g u:SU2)(t:ℝ)
    (h0:0<angle u)(hpi:angle u<Real.pi)
    (h0':0<angle (g*u*g⁻¹))(hpi':angle (g*u*g⁻¹)<Real.pi):
    anglePath (g*u*g⁻¹) t h0' hpi'=g*anglePath u t h0 hpi*g⁻¹:=by
  apply ActualSU2HaarU01.mat_injective
  change fundamental (anglePath (g*u*g⁻¹) t h0' hpi')=
    fundamental (g*anglePath u t h0 hpi*g⁻¹)
  have hθ:angle (g*u*g⁻¹)=angle u:=by
    unfold angle
    rw [actualOldAngleScalarConj432]
  simp only [actualOldAnglePathAffineMatrix432,hθ,angleScale,actualOldAngleScalarConj432,
    fund_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,one_mul,Matrix.mul_assoc]
  rw [←fund_mul,mul_inv_cancel,fund_one,Matrix.mul_one]
  simp [Matrix.mul_assoc]

/-- The original angle path is reproduced exactly on the inverse
by taking the adjoint of its affine matrix formula. Its real
coefficients are unchanged. -/
theorem actualOldAnglePathInv432(u:SU2)(t:ℝ)
    (h0:0<angle u)(hpi:angle u<Real.pi)
    (h0':0<angle u⁻¹)(hpi':angle u⁻¹<Real.pi):
    anglePath u⁻¹ t h0' hpi'=(anglePath u t h0 hpi)⁻¹:=by
  apply ActualSU2HaarU01.mat_injective
  have hθ:angle u⁻¹=angle u:=by unfold angle;rw [actualOldAngleScalarInv432]
  rw [actualOldAnglePathAffineMatrix432,show fundamental (anglePath u t h0 hpi)⁻¹=
    star (fundamental (anglePath u t h0 hpi)) by
      exact fund_inv _]
  rw [actualOldAnglePathAffineMatrix432]
  simp [hθ,angleScale,actualOldAngleScalarInv432,fund_inv,star_sub,
    Matrix.star_smul]

theorem actualOldPhysicalCompactClipConj432(g u:SU2)(d0:ℝ)(χ:ℝ→ℝ):
    compactClip (g*u*g⁻¹) d0 χ=g*compactClip u d0 χ*g⁻¹:=by
  unfold compactClip
  by_cases H:0<chord u∧chord u<2*d0∧d0<1
  · have H':0<chord (g*u*g⁻¹)∧chord (g*u*g⁻¹)<2*d0∧d0<1:=by
      simpa [chordConj] using H
    rw [dif_pos H,dif_pos H']
    simpa [chordConj] using actualOldAnglePathConj432 g u
      (χ (chord u^2/d0^2)) _ _ _ _
  · have H':¬(0<chord (g*u*g⁻¹)∧chord (g*u*g⁻¹)<2*d0∧d0<1):=by
      simpa [chordConj] using H
    simp [H,H']

theorem actualOldPhysicalCompactClipInv432(u:SU2)(d0:ℝ)(χ:ℝ→ℝ):
    compactClip u⁻¹ d0 χ=(compactClip u d0 χ)⁻¹:=by
  unfold compactClip
  by_cases H:0<chord u∧chord u<2*d0∧d0<1
  · have H':0<chord u⁻¹∧chord u⁻¹<2*d0∧d0<1:=by simpa [chordInv] using H
    rw [dif_pos H,dif_pos H']
    simpa [chordInv] using actualOldAnglePathInv432 u
      (χ (chord u^2/d0^2)) _ _ _ _
  · have H':¬(0<chord u⁻¹∧chord u⁻¹<2*d0∧d0<1):=by simpa [chordInv] using H
    simp [H,H']

theorem actualOldPhysicalCompactClipReversedLink432(a r:SU2)(d0:ℝ)(χ:ℝ→ℝ):
    compactClip (a⁻¹*r) d0 χ*r⁻¹=(compactClip (a*r⁻¹) d0 χ*r)⁻¹:=by
  have h:a⁻¹*r=r⁻¹*(a*r⁻¹)⁻¹*(r⁻¹)⁻¹:=by group
  rw [h,actualOldPhysicalCompactClipConj432,actualOldPhysicalCompactClipInv432]
  group

end
end XuGap.ActualRepairCompactAngle851
