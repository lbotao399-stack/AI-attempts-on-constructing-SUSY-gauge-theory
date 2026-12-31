import ActualFrameExpCore432
import OriginalActualRepairCompatiblePair851
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The literal compact clipping used by the native compatible pair,
expressed with removable real quaternion coordinates. No change of
law or selection; the smoothness of the scalar integral and entire
series, and their trigonometric evaluations, are separate analytic
source obligations. Source-only, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
 XuGap.ActualNativeCurvatureChord851
open scoped Matrix

def actualClipVector (u:SU2):Fin 3→ℝ:=
  ![(fundamental u 0 0).im,(fundamental u 0 1).re,(fundamental u 0 1).im]

def actualClipNormSq (u:SU2):ℝ:=∑i,actualClipVector u i^2

/-- Removable arcsin(sqrt s)/sqrt s: the integral is analytic on s<1.
The small positive-x0 quaternion chart is strictly within this domain. -/
def actualClipAsinFactor (s:ℝ):ℝ:=
  ∫t in (0:ℝ)..1, (Real.sqrt (1-s*t^2))⁻¹

def actualClipParameter (u:SU2)(d0:ℝ)(χ:ℝ→ℝ):ℝ:=
  if (1/2:ℝ)<(fundamental u 0 0).re then
    χ ((2-2*(fundamental u 0 0).re)/d0^2)*actualClipAsinFactor (actualClipNormSq u)
  else 0

/-- The entire scalar series apply to c² times the squared vector
norm, including at identity; no singular angleScale is evaluated. -/
def actualSmoothClipMatrix (u:SU2)(d0:ℝ)(χ:ℝ→ℝ):Mat2:=
  let c:=actualClipParameter u d0 χ
  let s:=c^2*actualClipNormSq u
  let b:=c*actualFrameSincSeries s
  quat (actualFrameCosSeries s)
    (b*actualClipVector u 0) (b*actualClipVector u 1) (b*actualClipVector u 2)

theorem actualClipNormSq_value (u:SU2):
    actualClipNormSq u=1-(fundamental u 0 0).re^2:=by
  have h:=physicalUnitNorm u
  simp [actualClipNormSq,actualClipVector,Fin.sum_univ_succ] at *
  nlinarith

theorem actualClipOnSmallChart (u:SU2)(d0:ℝ)(hd:0<d0)
    (hsmall:2*d0<1)(h:chord u<2*d0):
    (1/2:ℝ)<(fundamental u 0 0).re:=by
  have hs:=chord_sq u
  have hn:0≤chord u:=Real.sqrt_nonneg _
  have h2:chord u<1:=h.trans hsmall
  nlinarith [mul_pos (sub_pos.mpr h2) (show 0<1+chord u by linarith)]

/-- This source receives only named scalar function identities:
no independent matrix-valued compact clipping or smooth law. -/
theorem actualSmoothClipMatrix_eq (u:SU2)(d0:ℝ)(hd:0<d0)
    (hsmall:2*d0<1)(χ:ℝ→ℝ)(hχ:∀s,4≤s→χ s=0)
    (hcos:∀r:ℝ,actualFrameCosSeries (r^2)=Real.cos r)
    (hsinc:∀r:ℝ,r≠0→actualFrameSincSeries (r^2)=Real.sin r/r)
    (hsinc0:actualFrameSincSeries 0=1)
    (hasin:∀v:SU2,0<chord v→(1/2:ℝ)<(fundamental v 0 0).re→
      actualClipAsinFactor (actualClipNormSq v)=angle v/Real.sin (angle v)):
    actualSmoothClipMatrix u d0 χ=fundamental (compactClip u d0 χ):=by
  have hd1:d0<1:=by linarith
  have hn:0≤chord u:=Real.sqrt_nonneg _
  have hnorm:actualClipNormSq u=Real.sin (angle u)^2:=by
    rw [actualClipNormSq_value,←nativeAngleCos u]
    nlinarith [Real.sin_sq_add_cos_sq (angle u)]
  by_cases h:0<chord u ∧ chord u<2*d0 ∧ d0<1
  · have hx:=actualClipOnSmallChart u d0 hd hsmall h.2.1
    have h0:=anglePositive u h.1
    have hpi:=angleLtPi u (by linarith [h.2.1,h.2.2])
    have hsin:(Real.sin (angle u))≠0:=(Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
    let a:=χ (chord u^2/d0^2)
    have hc:actualClipParameter u d0 χ=a*angle u/Real.sin (angle u):=by
      unfold actualClipParameter a
      rw [if_pos hx,hasin u h.1 hx,←chord_sq u]
      ring
    have hr:(actualClipParameter u d0 χ)^2*actualClipNormSq u=(a*angle u)^2:=by
      rw [hc,hnorm]
      field_simp
    have hb:actualClipParameter u d0 χ*actualFrameSincSeries ((a*angle u)^2)=angleScale u a:=by
      by_cases ha:a*angle u=0
      · rw [hc,ha]
        simp [angleScale,ha,hsinc0]
      · rw [hsinc _ ha,hc]
        unfold angleScale
        have ha0 : a ≠ 0 := fun hza => ha (by simp [hza])
        field_simp [ha0,hsin,h0.ne'] <;> ring
    unfold actualSmoothClipMatrix compactClip
    rw [dif_pos h,anglePath,unitQuat_fund]
    dsimp only
    rw [hr,hcos,hb]
    rfl
  · have hz:chord u=0 ∨ 2*d0≤chord u:=by
      by_contra hh
      push_neg at hh
      exact h ⟨lt_of_le_of_ne hn (Ne.symm hh.1),hh.2,hd1⟩
    unfold compactClip
    rw [dif_neg h]
    rcases hz with hz|hz
    · have hu:=chordZero u hz
      subst u
      have hvec:actualClipVector (1:SU2)=0:=by
        ext i
        fin_cases i <;> simp [actualClipVector,show fundamental (1:SU2)=(1:Mat2) from rfl]
      simp [actualSmoothClipMatrix,actualClipNormSq,hvec,
        show actualFrameCosSeries 0=1 by simpa using hcos 0,quat,
        show fundamental (1:SU2)=(1:Mat2) from rfl]
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    · have hratio:4≤chord u^2/d0^2:=by
        apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hn (by positivity:0≤2*d0))]
      have hc:actualClipParameter u d0 χ=0:=by
        unfold actualClipParameter
        split
        · rw [←chord_sq u,hχ _ hratio,zero_mul]
        · rfl
      simp [actualSmoothClipMatrix,hc,show actualFrameCosSeries 0=1 by simpa using hcos 0,
        quat,show fundamental (1:SU2)=(1:Mat2) from rfl]
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- Actual clipped relative field in the same native stored gauge link.
Multiplication by the literal replica is on the right. -/
def actualSmoothClippedLink {n:ℕ}[NeZero n](V R:Config n)(d0:ℝ)(χ:ℝ→ℝ)(l:Link n):Mat2:=
  actualSmoothClipMatrix (V l*(R l)⁻¹) d0 χ * fundamental (R l)

/-- The final matrix factor equality is only physical multiplication;
the clip expression does not introduce a new group-valued field. -/
theorem actualSmoothClippedLink_eq {n:ℕ}[NeZero n](V R:Config n)(d0:ℝ)(χ:ℝ→ℝ)(l:Link n)
    (hclip:actualSmoothClipMatrix (V l*(R l)⁻¹) d0 χ=
      fundamental (compactClip (V l*(R l)⁻¹) d0 χ)):
    actualSmoothClippedLink V R d0 χ l=fundamental (clippedField V R d0 χ l):=by
  unfold actualSmoothClippedLink clippedField
  rw [hclip,fund_mul]

end Step17Source.Occupied.HardTwo
