import OriginalActualNativeAdjointPathLipschitz851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Actual SU2 real quaternion logarithm chart of Repair(1). If a
nontrivial cutoff lies in the genuine chart, its clipped angle remains
on the exact compact group and its native physical chord decreases.
Outside the support the literal clipped relative field is identity. -/
namespace XuGap.ActualRepairCompactAngle851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open scoped Matrix BigOperators
noncomputable section

def quat (a b c d:ℝ):Mat2 := !![a+b*Complex.I,c+d*Complex.I; -c+d*Complex.I,a-b*Complex.I]

theorem quatUnitary (a b c d:ℝ)(h:a^2+b^2+c^2+d^2=1):quat a b c d∈Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quat,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im] <;> nlinarith
  · change Matrix.det (quat a b c d)=1
    rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [quat,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im] <;> nlinarith

def unitQuat (a b c d:ℝ)(h:a^2+b^2+c^2+d^2=1):SU2:=
  Classical.choose (ActualSU2HaarU01.mat_surjective_special (quat a b c d) (quatUnitary a b c d h))

theorem unitQuat_fund (a b c d:ℝ)(h:a^2+b^2+c^2+d^2=1):fundamental (unitQuat a b c d h)=quat a b c d:=
  Classical.choose_spec (ActualSU2HaarU01.mat_surjective_special (quat a b c d) (quatUnitary a b c d h))

def angle (u:SU2):ℝ:=Real.arccos (fundamental u 0 0).re

theorem nativeAngleCos (u:SU2):Real.cos (angle u)=(fundamental u 0 0).re:=by
  have h:=physicalUnitNorm u
  unfold angle
  apply Real.cos_arccos <;> nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re,
    sq_nonneg (fundamental u 0 1).im]

theorem anglePositive (u:SU2)(h:0<chord u):0<angle u:=by
  apply Real.arccos_pos.mpr
  have hs:=chord_sq u
  nlinarith

theorem angleLtPi (u:SU2)(h:chord u<2):angle u<Real.pi:=by
  apply Real.arccos_lt_pi.mpr
  have hs:=chord_sq u
  have hnonneg:0≤chord u:=Real.sqrt_nonneg _
  have h2:=mul_pos (sub_pos.mpr h) (by linarith only [hnonneg] : 0<2+chord u)
  nlinarith only [h2,hs]

def angleScale (u:SU2)(t:ℝ):ℝ:=Real.sin (t*angle u)/Real.sin (angle u)

theorem angleQuatNorm (u:SU2)(t:ℝ)(h0:0<angle u)(hpi:angle u<Real.pi):
    Real.cos (t*angle u)^2+(angleScale u t*(fundamental u 0 0).im)^2+
      (angleScale u t*(fundamental u 0 1).re)^2+(angleScale u t*(fundamental u 0 1).im)^2=1:=by
  have h:=physicalUnitNorm u
  rw [←nativeAngleCos u] at h
  have hs:Real.sin (angle u)^2=(fundamental u 0 0).im^2+(fundamental u 0 1).re^2+(fundamental u 0 1).im^2:=by
    nlinarith [Real.sin_sq_add_cos_sq (angle u)]
  have hn:Real.sin (angle u)≠0:=(Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  unfold angleScale
  have he : (Real.sin (t*angle u)/Real.sin (angle u))^2 *
      ((fundamental u 0 0).im^2+(fundamental u 0 1).re^2+(fundamental u 0 1).im^2)=Real.sin (t*angle u)^2:=by
    rw [←hs]
    field_simp
  calc
    _=Real.cos (t*angle u)^2+(Real.sin (t*angle u)/Real.sin (angle u))^2 *
      ((fundamental u 0 0).im^2+(fundamental u 0 1).re^2+(fundamental u 0 1).im^2):=by ring
    _=1:=by rw [he]; nlinarith [Real.sin_sq_add_cos_sq (t*angle u)]

def anglePath (u:SU2)(t:ℝ)(h0:0<angle u)(hpi:angle u<Real.pi):SU2:=
  unitQuat (Real.cos (t*angle u)) (angleScale u t*(fundamental u 0 0).im)
    (angleScale u t*(fundamental u 0 1).re) (angleScale u t*(fundamental u 0 1).im)
    (angleQuatNorm u t h0 hpi)

theorem anglePath_chord (u:SU2)(t:ℝ)(h0:0<angle u)(hpi:angle u<Real.pi)(ht0:0≤t)(ht1:t≤1):
    chord (anglePath u t h0 hpi)≤chord u:=by
  have hcos:Real.cos (angle u)≤Real.cos (t*angle u):=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht0 h0.le) hpi.le (mul_le_of_le_one_left h0.le ht1)
  unfold chord
  apply Real.sqrt_le_sqrt
  rw [traceReal_eq,traceReal_eq,←nativeAngleCos u]
  have hr:(fundamental (anglePath u t h0 hpi) 0 0).re=Real.cos (t*angle u):=by
    unfold anglePath
    rw [unitQuat_fund]
    change ((Real.cos (t*angle u):ℂ)+(angleScale u t*(fundamental u 0 0).im:ℝ)*Complex.I).re=_
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [hr]
  linarith

def compactClip (u:SU2)(d0:ℝ)(χ:ℝ→ℝ):SU2:=
  if h:0<chord u ∧ chord u<2*d0 ∧ d0<1 then
    anglePath u (χ (chord u^2/d0^2)) (anglePositive u h.1) (angleLtPi u (by linarith [h.2.1,h.2.2]))
  else 1

theorem compactClipCap (u:SU2)(d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1):
    chord (compactClip u d0 χ)≤2*d0:=by
  unfold compactClip
  split
  · rename_i h
    exact (anglePath_chord _ _ _ _ (hχ _).1 (hχ _).2).trans h.2.1.le
  · have h1:chord (1:SU2)=0:=by
      unfold chord traceReal
      rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
      norm_num [Matrix.trace,Fin.sum_univ_two]
    rw [h1]
    positivity

end
end XuGap.ActualRepairCompactAngle851
#print axioms XuGap.ActualRepairCompactAngle851.quatUnitary
#print axioms XuGap.ActualRepairCompactAngle851.angleQuatNorm
#print axioms XuGap.ActualRepairCompactAngle851.anglePath_chord
#print axioms XuGap.ActualRepairCompactAngle851.compactClipCap
