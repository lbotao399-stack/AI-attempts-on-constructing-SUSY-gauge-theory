import XuGap.WardAxes
import XuGap.OriginalNativeBondNoise944
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Literal original SU2 quaternion coordinates and Haar rotor
moment identity, the first native source for the two radial
partition hypotheses of OriginalNativeComplexRosterAbs944.
No identification with an independently constructed Haar measure. -/
noncomputable section
namespace XuGap.ActualNativeSU2HaarRotorCoordinates
open MeasureTheory Matrix Complex
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.Measured

def q0 (u:SU2):ℝ:=traceReal (fundamental u)/2
def qb (u:SU2)(b:Fin 3):ℝ:=colorCoeff (fundamental u) b

/-- The actual determinant-one unitary matrix has the
quaternionic shape, derived using its literal adjugate. -/
theorem actual_su2_shape (u:SU2):
    fundamental u 1 1=star (fundamental u 0 0) ∧
    fundamental u 1 0= -star (fundamental u 0 1):=by
  let A:Mat2:=fundamental u
  let B:Mat2:=!![A 1 1,-A 0 1;-A 1 0,A 0 0]
  have hdet:A 0 0*A 1 1-A 0 1*A 1 0=1:=by
    simpa [A,Matrix.det_fin_two] using fund_det u
  have hBA:B*A=1:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      first | ring | linear_combination hdet
  have hB:B=star A:=by
    calc
      B=B*(A*star A):=by rw [show A*star A=1 from fund_unitaryR u,mul_one]
      _=(B*A)*star A:=by rw [mul_assoc]
      _=star A:=by rw [hBA,one_mul]
  have h00:=congrArg (fun M:Mat2=>M 0 0) hB
  have h10:=congrArg (fun M:Mat2=>M 1 0) hB
  change A 1 1=star (A 0 0) at h00
  change -A 1 0=star (A 0 1) at h10
  exact ⟨h00,neg_eq_iff_eq_neg.mp h10⟩

/-- Real trace and three actual color coefficients are the
four quaternion coordinates of the ACTUAL matrix. -/
theorem actual_q_coordinates (u:SU2):
    q0 u=(fundamental u 0 0).re ∧
    qb u 0=(fundamental u 0 1).im ∧
    qb u 1=(fundamental u 0 1).re ∧
    qb u 2=(fundamental u 0 0).im:=by
  obtain ⟨hd,hc⟩:=actual_su2_shape u
  obtain ⟨h0,h1,h2⟩:=colorCoeff_formula (fundamental u)
  unfold q0 qb
  rw [h0,h1,h2,hd,hc]
  simp [traceReal,Matrix.trace,Fin.sum_univ_two,Complex.add_re,Complex.conj_re,
    Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem actual_q_unit (u:SU2):q0 u^2+∑ b:Fin 3,(qb u b)^2=1:=by
  obtain ⟨h0,h1,h2,h3⟩:=actual_q_coordinates u
  obtain ⟨hd,hc⟩:=actual_su2_shape u
  have hu:=congrArg (fun M:Mat2=>(M 0 0).re) (fund_unitaryL u)
  simp [Matrix.star_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
    Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,hc,
    Complex.neg_re,Complex.neg_im] at hu
  rw [Fin.sum_univ_three,h0,h1,h2,h3]
  nlinarith

theorem actual_q0_bound (u:SU2):|q0 u|≤1:=by
  have h:=actual_q_unit u
  have hsum:0≤∑b:Fin 3,(qb u b)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (q0 u-1),sq_nonneg (q0 u+1)]

theorem q0_continuous : Continuous q0:=by
  unfold q0 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  fun_prop

theorem qb_continuous (b:Fin 3):Continuous (fun u=>qb u b):=by
  unfold qb colorCoeff traceReal fundamental XuGap.ActualSU2HaarU01.mat
  fun_prop

/-- EXACT scalar-coordinate rotor action on the actual
native Haar group, without replacing the link law. -/
theorem actual_q0_rotor (u:SU2)(b:Fin 3)(t:ℝ):
    q0 (colorCurve b t*u)=Real.cos t*q0 u-Real.sin t*qb u b:=by
  unfold q0 qb colorCoeff
  rw [fund_mul]
  change traceReal (rotor b t*fundamental u)/2=_
  unfold rotor
  rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc]
  simp [traceReal,Matrix.trace_add,Matrix.trace_smul,Complex.real_smul,
    Complex.add_re,Complex.mul_re] <;> ring

def haarMoment (k:ℕ):ℝ:=∫ u:SU2,(q0 u)^k ∂gaugeHaar

theorem haarMoment_zero:haarMoment 0=1:=by
  simp [haarMoment]

theorem actual_moment_rotor (k:ℕ)(b:Fin 3)(t:ℝ):
    (∫u:SU2,(Real.cos t*q0 u-Real.sin t*qb u b)^k ∂gaugeHaar)=haarMoment k:=by
  simp_rw [←actual_q0_rotor]
  unfold haarMoment
  exact integral_mul_left_eq_self (fun u:SU2=>(q0 u)^k) (colorCurve b t)

theorem haarMoment_odd (k:ℕ)(hk:Odd k):haarMoment k=0:=by
  have h:=actual_moment_rotor k 0 Real.pi
  simp [Real.cos_pi,Real.sin_pi] at h
  have hneg:(∫u:SU2,(-q0 u)^k ∂gaugeHaar)=-haarMoment k:=by
    simp_rw [hk.neg_pow]
    rw [integral_neg,haarMoment]
  rw [hneg] at h
  linarith

theorem actual_price_q0 (u:SU2):originalNativeBondPrice944 u=1-q0 u:=rfl

end XuGap.ActualNativeSU2HaarRotorCoordinates
#print axioms XuGap.ActualNativeSU2HaarRotorCoordinates.actual_q_unit
#print axioms XuGap.ActualNativeSU2HaarRotorCoordinates.actual_moment_rotor
