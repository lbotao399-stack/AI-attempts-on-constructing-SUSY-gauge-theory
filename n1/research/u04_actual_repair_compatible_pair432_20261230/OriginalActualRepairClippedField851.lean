import OriginalActualRepairCompactAngle851
import OriginalActualRepairPathCompatibility851
import Mathlib.Tactic

/-! The actual radial clipping equals the original link if the
literal chi=1 region is reached, and differs from the literal
replica by at most 2d0 on every array, without a global logarithm. -/
namespace XuGap.ActualRepairClippedField851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
 ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section

theorem chordZero (u:SU2)(h:chord u=0):u=1:=by
  have hu := fundamentalChordNorm u
  rw [h,norm_eq_zero,sub_eq_zero] at hu
  apply ActualSU2HaarU01.mat_injective
  exact hu.symm

theorem anglePathOne (u:SU2)(h0:0<angle u)(hpi:angle u<Real.pi):
    anglePath u 1 h0 hpi=u:=by
  have hn:Real.sin (angle u)≠0:=(Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have ht:angleScale u 1=1:=by simp [angleScale,hn]
  apply ActualSU2HaarU01.mat_injective
  change fundamental (anglePath u 1 h0 hpi)=fundamental u
  unfold anglePath
  rw [unitQuat_fund,ht,one_mul,one_mul,one_mul,one_mul,nativeAngleCos]
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  calc
    _=!![z,w;-star w,star z]:=by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [quat,z,w,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
          Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    _=_:=(fundamental_form u).symm

theorem compactClipSmall (u:SU2)(d0:ℝ)(hd:0<d0)(hd1:d0<1)
    (χ:ℝ→ℝ)(hχ:∀s,s≤1→χ s=1)(h:chord u≤d0):
    compactClip u d0 χ=u:=by
  have hnonneg:0≤chord u:=Real.sqrt_nonneg _
  by_cases hz:chord u=0
  · unfold compactClip
    rw [dif_neg (by intro h; linarith only [h.1,hz])]
    exact (chordZero u hz).symm
  · have hp:0<chord u:=lt_of_le_of_ne hnonneg (Ne.symm hz)
    have hchart:0<chord u ∧ chord u<2*d0 ∧ d0<1:=⟨hp,by linarith,hd1⟩
    have hs:chord u^2/d0^2≤1:=by
      apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hnonneg hd.le)]
    unfold compactClip
    rw [dif_pos hchart,hχ _ hs]
    exact anglePathOne _ _ _

variable {n:ℕ}[NeZero n]

def clippedField (V R:Config n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  fun l=>compactClip (V l*(R l)⁻¹) d0 χ * R l

omit [NeZero n] in
theorem clippedFieldRelative (V R:Config n)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)(l:Link n):
    chord (clippedField V R d0 χ l*(R l)⁻¹)≤2*d0:=by
  unfold clippedField
  rw [mul_assoc,mul_inv_cancel,mul_one]
  exact compactClipCap _ _ hd _ hχ

omit [NeZero n] in
theorem clippedFieldUnchanged (V R:Config n)(d0:ℝ)(hd:0<d0)(hd1:d0<1)
    (χ:ℝ→ℝ)(hχ:∀s,s≤1→χ s=1)(l:Link n)
    (hclose:chord (V l*(R l)⁻¹)≤d0):
    clippedField V R d0 χ l=V l:=by
  unfold clippedField
  rw [compactClipSmall _ _ hd hd1 _ hχ hclose,mul_assoc,inv_mul_cancel,mul_one]

end
end XuGap.ActualRepairClippedField851
#print axioms XuGap.ActualRepairClippedField851.anglePathOne
#print axioms XuGap.ActualRepairClippedField851.compactClipSmall
#print axioms XuGap.ActualRepairClippedField851.clippedFieldRelative
#print axioms XuGap.ActualRepairClippedField851.clippedFieldUnchanged
