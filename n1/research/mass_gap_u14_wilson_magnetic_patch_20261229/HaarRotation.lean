import WilsonPatch.GaugePrice
import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The three rotation fields in the original compact group
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_form fund_unitaryR)
open Matrix
open scoped ComplexConjugate

def scalar (u : SU2) : ℝ := (fundamental u 0 0).re

def vector (i : Fin 3) (u : SU2) : ℝ :=
  ![(fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im] i

theorem scalar_real (u : SU2) : traceReal (fundamental u) = 2*scalar u := by
  have h := congrArg (fun A : Mat2 => A 1 1) (fundamental_form u)
  simp [traceReal,Matrix.trace,Fin.sum_univ_two,h,scalar]
  ring

theorem scalar_unit (u : SU2) :
    scalar u ^ 2 + (vector 0 u ^ 2 + vector 1 u ^ 2 + vector 2 u ^ 2) = 1 := by
  have h := congrArg (fun A : Mat2 => (A 0 0).re) (fund_unitaryR u)
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re] at h
  simp [scalar,vector]
  nlinarith

theorem continuous_scalar : Continuous scalar :=
  Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp
    fundamental_continuous))

theorem continuous_vector (i : Fin 3) : Continuous (vector i) := by
  have c (j : Fin 2) : Continuous (fun u => fundamental u 0 j) :=
    (continuous_apply j).comp ((continuous_apply 0).comp fundamental_continuous)
  fin_cases i
  · exact Complex.continuous_im.comp (c 1)
  · exact Complex.continuous_re.comp (c 1)
  · exact Complex.continuous_im.comp (c 0)

def wheel (i : Fin 3) (t : ℝ) : Mat2 :=
  (Real.cos t:ℂ) • (1:Mat2) + (Real.sin t:ℂ) • colorBasis i

theorem wheel_star (i : Fin 3) (t : ℝ) : star (wheel i t) = Matrix.adjugate (wheel i t) := by
  rw [show star (wheel i t) = (wheel i t)ᴴ from rfl,Matrix.adjugate_fin_two]
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [wheel,colorBasis,Matrix.conjTranspose_apply,Matrix.one_apply,
      -Complex.ofReal_sin,-Complex.ofReal_cos]

theorem wheel_det (i : Fin 3) (t : ℝ) : (wheel i t).det = 1 := by
  have h : (Real.sin t:ℂ)^2 + (Real.cos t:ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  fin_cases i <;>
    simp [Matrix.det_fin_two,wheel,colorBasis,Matrix.one_apply,-Complex.ofReal_sin,-Complex.ofReal_cos]
  · linear_combination h - (Real.sin t:ℂ)^2 * Complex.I_sq
  · linear_combination h
  · linear_combination h - (Real.sin t:ℂ)^2 * Complex.I_sq

def turn (i : Fin 3) (t : ℝ) : SU2 :=
  ⟨⟨wheel i t,by
     change star (wheel i t)*wheel i t = 1 ∧ wheel i t*star (wheel i t) = 1
     rw [wheel_star,Matrix.adjugate_mul,Matrix.mul_adjugate,wheel_det,one_smul]
     exact ⟨rfl,rfl⟩⟩,wheel_det i t⟩

theorem rotate (i : Fin 3) (t : ℝ) (u : SU2) :
    scalar (turn i t*u) = Real.cos t*scalar u - Real.sin t*vector i u ∧
    vector i (turn i t*u) = Real.sin t*scalar u + Real.cos t*vector i u := by
  have a : fundamental (turn i t) = wheel i t := rfl
  have b := congrArg (fun A : Mat2 => A 1 0) (fundamental_form u)
  have c := congrArg (fun A : Mat2 => A 1 1) (fundamental_form u)
  unfold scalar vector
  simp only [fund_mul,a]
  fin_cases i <;> constructor <;>
    simp [wheel,Matrix.mul_apply,Fin.sum_univ_two,colorBasis,
      Matrix.one_apply,b,c,Complex.mul_re,Complex.mul_im,-Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    ring

#print axioms XuGap.MagneticGrid.WilsonPatch.scalar
#print axioms XuGap.MagneticGrid.WilsonPatch.vector
#print axioms XuGap.MagneticGrid.WilsonPatch.scalar_real
#print axioms XuGap.MagneticGrid.WilsonPatch.scalar_unit
#print axioms XuGap.MagneticGrid.WilsonPatch.continuous_scalar
#print axioms XuGap.MagneticGrid.WilsonPatch.continuous_vector
#print axioms XuGap.MagneticGrid.WilsonPatch.wheel
#print axioms XuGap.MagneticGrid.WilsonPatch.wheel_star
#print axioms XuGap.MagneticGrid.WilsonPatch.wheel_det
#print axioms XuGap.MagneticGrid.WilsonPatch.turn
#print axioms XuGap.MagneticGrid.WilsonPatch.rotate

end XuGap.MagneticGrid.WilsonPatch
