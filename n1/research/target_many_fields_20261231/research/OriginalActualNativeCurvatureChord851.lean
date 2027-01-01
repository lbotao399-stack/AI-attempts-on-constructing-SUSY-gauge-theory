import XuGap.ActualU1AdjointAlgebraU01
import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualNativeCurvatureChord851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators
noncomputable section

/-- Original normalized actual SU2 chord r²=2−ReTr in the physical
fundamental convention (half Frobenius squared). -/
def chord (U:SU2):ℝ := Real.sqrt (2-traceReal (fundamental U))

/-- Literal actual real i-Pauli curvature coordinate of the native
compact group element; equivalently its skew projection. -/
def curvature (U:SU2) : Fin 3→ℝ :=
  fun a=>colorCoeff (fundamental U) a

theorem physicalUnitNorm (U:SU2) :
    (fundamental U 0 0).re^2+(fundamental U 0 0).im^2+
      (fundamental U 0 1).re^2+(fundamental U 0 1).im^2=1 := by
  let z := fundamental U 0 0
  let w := fundamental U 0 1
  have hU : fundamental U=!![z,w;-star w,star z] := fundamental_form U
  have hu:=congrArg (fun A:Mat2=>(A 0 0).re) (fund_unitaryR U)
  rw [hU] at hu
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.add_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im] at hu
  change z.re^2+z.im^2+w.re^2+w.im^2=1
  nlinarith

theorem traceReal_eq (U:SU2) :
    traceReal (fundamental U)=2*(fundamental U 0 0).re := by
  let z := fundamental U 0 0
  let w := fundamental U 0 1
  have hU:fundamental U=!![z,w;-star w,star z]:=fundamental_form U
  change traceReal (fundamental U)=2*z.re
  rw [hU]
  simp [traceReal,Matrix.trace,Fin.sum_univ_two]
  ring

theorem chord_sq (U:SU2) :
    chord U^2=2-2*(fundamental U 0 0).re := by
  unfold chord
  rw [traceReal_eq,Real.sq_sqrt]
  nlinarith [physicalUnitNorm U,sq_nonneg (fundamental U 0 0).im,
    sq_nonneg (fundamental U 0 1).re,sq_nonneg (fundamental U 0 1).im]

theorem curvature_sq (U:SU2) :
    ∑ a:Fin 3,(curvature U a)^2=1-(fundamental U 0 0).re^2 := by
  let z := fundamental U 0 0
  let w := fundamental U 0 1
  have hU:fundamental U=!![z,w;-star w,star z]:=fundamental_form U
  rcases colorCoeff_formula (fundamental U) with ⟨h0,h1,h2⟩
  unfold curvature
  rw [Fin.sum_univ_three,h0,h1,h2]
  change _=1-z.re^2
  rw [hU] at *
  norm_num [Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] at *
  have h:=physicalUnitNorm U
  change z.re^2+z.im^2+w.re^2+w.im^2=1 at h
  nlinarith

/-- Actual primary direct row chord identity, for EVERY actual real
SU2 input, including hard fields and both predictor branches. -/
theorem curvature_chord_exact (U:SU2) :
    ∑ a:Fin 3,(curvature U a)^2=chord U^2-chord U^4/4 := by
  rw [curvature_sq]
  have h:=chord_sq U
  nlinarith only [h,congrArg (fun x:ℝ=>x*x) h]

theorem curvature_chord_le (U:SU2) :
    ∑ a:Fin 3,(curvature U a)^2≤chord U^2 := by
  rw [curvature_chord_exact]
  nlinarith [sq_nonneg (chord U^2)]

end
end XuGap.ActualNativeCurvatureChord851
#print axioms XuGap.ActualNativeCurvatureChord851.physicalUnitNorm
#print axioms XuGap.ActualNativeCurvatureChord851.chord_sq
#print axioms XuGap.ActualNativeCurvatureChord851.curvature_chord_exact
#print axioms XuGap.ActualNativeCurvatureChord851.curvature_chord_le
