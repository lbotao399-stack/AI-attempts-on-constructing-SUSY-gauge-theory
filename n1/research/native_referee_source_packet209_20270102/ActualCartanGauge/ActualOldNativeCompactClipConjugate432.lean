import OriginalActualRepairCompactAngle851
import OriginalActualRepairPathCompatibility851
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1800000

theorem actualOldNativeChordConjugate432(g u:SU2):chord (g*u*g⁻¹)=chord u:=
  XuGap.ActualRepairPathCompatibility851.chordConj u g

theorem actualOldNativeFundReConjugate432(g u:SU2):
    (fundamental (g*u*g⁻¹) 0 0).re=(fundamental u 0 0).re:=by
  have h:=congrArg (fun x:ℝ=>x^2) (actualOldNativeChordConjugate432 g u)
  rw [chord_sq,chord_sq] at h
  linarith

theorem actualOldNativeAngleConjugate432(g u:SU2):angle (g*u*g⁻¹)=angle u:=by
  unfold angle
  rw [actualOldNativeFundReConjugate432]

theorem actualOldNativeAnglePathFundAffine432(u:SU2)(t:ℝ)(h0:0<angle u)(hpi:angle u<Real.pi):
    fundamental (anglePath u t h0 hpi)=
      ((Real.cos (t*angle u)-angleScale u t*(fundamental u 0 0).re:ℝ):ℂ) • (1:Mat2)+
      ((angleScale u t:ℝ):ℂ) • fundamental u:=by
  unfold anglePath
  rw [unitQuat_fund]
  have hU:=fundamental_form u
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  change fundamental u=!![z,w;-star w,star z] at hU
  -- Keep the real angle scalars from the same group element; compare
  -- its four exact fundamental entries without replacing the chart.
  let a:=Real.cos (t*angle u)
  let b:=angleScale u t
  change quat a (b*z.im) (b*w.re) (b*w.im)=
    ((a-b*z.re:ℝ):ℂ) • (1:Mat2)+((b:ℝ):ℂ) • fundamental u
  rw [hU]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quat,Matrix.one_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem actualOldNativeAnglePathConjugate432(g u:SU2)(t:ℝ)
    (h0:0<angle u)(hpi:angle u<Real.pi)
    (h0':0<angle (g*u*g⁻¹))(hpi':angle (g*u*g⁻¹)<Real.pi):
    anglePath (g*u*g⁻¹) t h0' hpi'=g*anglePath u t h0 hpi*g⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (anglePath (g*u*g⁻¹) t h0' hpi')=fundamental (g*anglePath u t h0 hpi*g⁻¹)
  rw [actualOldNativeAnglePathFundAffine432 (g*u*g⁻¹) t h0' hpi']
  have hR:fundamental (g*anglePath u t h0 hpi*g⁻¹)=fundamental g*
      (((Real.cos (t*angle u)-angleScale u t*(fundamental u 0 0).re:ℝ):ℂ) • (1:Mat2)+
        ((angleScale u t:ℝ):ℂ) • fundamental u)*fundamental g⁻¹:=by
    rw [fund_mul,fund_mul,actualOldNativeAnglePathFundAffine432 u t h0 hpi]
  rw [hR]
  have hRe:=actualOldNativeFundReConjugate432 g u
  have hA:=actualOldNativeAngleConjugate432 g u
  have hS:angleScale (g*u*g⁻¹) t=angleScale u t:=by unfold angleScale;rw [hA]
  rw [hA,hS,hRe,show fundamental (g*u*g⁻¹)=fundamental g*fundamental u*fundamental g⁻¹ by rw [fund_mul,fund_mul]]
  have he:fundamental g*fundamental g⁻¹=(1:Mat2):=by rw [←fund_mul,mul_inv_cancel,fund_one]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,he]

theorem actualOldNativeCompactClipConjugate432(g u:SU2)(d0:ℝ)(χ:ℝ→ℝ):
    compactClip (g*u*g⁻¹) d0 χ=g*compactClip u d0 χ*g⁻¹:=by
  unfold compactClip
  have hch:=actualOldNativeChordConjugate432 g u
  by_cases h:0<chord u ∧ chord u<2*d0 ∧ d0<1
  · have h':0<chord (g*u*g⁻¹)∧chord (g*u*g⁻¹)<2*d0∧d0<1:=by rw [hch];exact h
    rw [dif_pos h',dif_pos h]
    have ht:χ (chord (g*u*g⁻¹)^2/d0^2)=χ (chord u^2/d0^2):=by rw [hch]
    -- Proof arguments depend only on the cut chart; the scalar rewrite
    -- leaves the same original anglePath by proof irrelevance.
    rw [ht]
    exact actualOldNativeAnglePathConjugate432 g u _ _ _ _ _
  · have h':¬(0<chord (g*u*g⁻¹)∧chord (g*u*g⁻¹)<2*d0∧d0<1):=by rw [hch];exact h
    rw [dif_neg h',dif_neg h,mul_one,mul_inv_cancel]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompactClipConjugate432
