import OriginalActualFrameProjectedHessian851
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Explicit actual near-identity quaternion scalar coordinate:
sqrt(1−|z|²). First and second true coordinate derivatives on the
real positive branch, with the exact fixed three-component
perturbation bound needed by the normalized physical frame Hessian. -/
namespace XuGap.ActualFrameSqrtChart851
open scoped BigOperators
noncomputable section
abbrev ZVec:=Fin 3→ℝ

def squareSum (z:ZVec):ℝ:=∑ i,z i^2
def qScalar (z:ZVec):ℝ:=Real.sqrt (1-squareSum z)
def coordShift (z:ZVec)(j:Fin 3)(u:ℝ):ZVec:=fun k=>z k+(if k=j then u else 0)
def qScalarD (z:ZVec)(j:Fin 3):ℝ:=-z j/qScalar z
def qScalarDD (z:ZVec)(j k:Fin 3):ℝ:=
  -(if j=k then 1 else 0)/qScalar z-z j*z k/(qScalar z)^3

theorem squareSumShift (z:ZVec)(j:Fin 3)(u:ℝ):
    squareSum (coordShift z j u)=squareSum z+2*z j*u+u^2:=by
  unfold squareSum coordShift
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

theorem qScalarPositive (z:ZVec)(h:squareSum z<1):0<qScalar z:=
  Real.sqrt_pos.mpr (by linarith)

theorem actualScalarD (z:ZVec)(j:Fin 3)(h:squareSum z<1):
    HasDerivAt (fun u:ℝ=>qScalar (coordShift z j u)) (qScalarD z j) 0:=by
  have hP:HasDerivAt (fun u:ℝ=>1-(squareSum z+2*z j*u+u^2)) (-2*z j) 0:=by
    have hi:HasDerivAt (fun u:ℝ=>u) 1 0:=hasDerivAt_id 0
    have hd:HasDerivAt (fun u:ℝ=>1-(squareSum z+2*z j*u+u^2)) (0-((0+(2*z j*1))+(2:ℕ)*(0:ℝ)^(2-1)*1)) 0:=
      (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((hasDerivAt_const (0:ℝ) (squareSum z)).add
        (hi.const_mul (2*z j))).add (hi.pow 2))
    simpa using hd
  have hs:=hP.sqrt (by simp;linarith)
  convert hs using 1
  · ext u
    unfold qScalar
    rw [squareSumShift]
  · unfold qScalarD qScalar
    simp
    have hp:Real.sqrt (1-squareSum z)≠0:=ne_of_gt (qScalarPositive z h)
    field_simp

theorem coordShiftRead (z:ZVec)(j k:Fin 3):
    HasDerivAt (fun u:ℝ=>coordShift z k u j) (if j=k then 1 else 0) 0:=by
  by_cases h:j=k
  · simpa [coordShift,h] using ((hasDerivAt_id (0:ℝ)).const_add (z j))
  · simpa [coordShift,h] using (hasDerivAt_const (0:ℝ) (z j))

theorem actualScalarDD (z:ZVec)(j k:Fin 3)(h:squareSum z<1):
    HasDerivAt (fun u:ℝ=>qScalarD (coordShift z k u) j) (qScalarDD z j k) 0:=by
  have hden:=actualScalarD z k h
  have hnum:HasDerivAt (fun u:ℝ=>-coordShift z k u j) (-(if j=k then 1 else 0)) 0:=(coordShiftRead z j k).neg
  have hpos:0<qScalar z:=qScalarPositive z h
  have h0:coordShift z k 0=z:=by funext i;simp [coordShift]
  have hd:=hnum.div hden (by rw [h0];exact hpos.ne')
  have he:((-(if j=k then 1 else 0):ℝ)*qScalar (coordShift z k 0)-(-coordShift z k 0 j)*qScalarD z k)/(qScalar (coordShift z k 0))^2=qScalarDD z j k:=by
    rw [h0]
    unfold qScalarDD qScalarD
    field_simp [hpos.ne']
  rw [←he]
  exact hd

theorem scalarChartBounds (z:ZVec)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hz:∀i,|z i|≤δ):
    (1/2:ℝ)≤qScalar z ∧ qScalar z≤1 ∧ |qScalar z-1|≤3*δ^2:=by
  have hsum:0≤squareSum z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hs:squareSum z≤3*δ^2:=by
    unfold squareSum
    calc
      _≤∑ _i:Fin 3,δ^2:=Finset.sum_le_sum fun i _=>by simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (z i)) (hz i) 2)
      _=_:=by simp [nsmul_eq_mul]
  have hsq:qScalar z^2=1-squareSum z:=Real.sq_sqrt (by nlinarith)
  have hp:0≤qScalar z:=Real.sqrt_nonneg _
  have hlo:(1/2:ℝ)≤qScalar z:=by nlinarith
  have hhi:qScalar z≤1:=by nlinarith
  refine ⟨hlo,hhi,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  nlinarith

theorem actualScalarFirstPrice (z:ZVec)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hz:∀i,|z i|≤δ)(j:Fin 3):
    |qScalarD z j|≤2*δ:=by
  obtain ⟨hl,_,_⟩:=scalarChartBounds z δ hδ hsmall hz
  unfold qScalarD
  rw [abs_div,abs_neg,abs_of_nonneg (by linarith:0≤qScalar z)]
  apply (div_le_iff₀ (by linarith:0<qScalar z)).mpr
  nlinarith [hz j]

theorem actualScalarSecondPrice (z:ZVec)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hz:∀i,|z i|≤δ)
    (j k:Fin 3):|qScalarDD z j k+(if j=k then 1 else 0)|≤14*δ^2:=by
  obtain ⟨hl,hhi,hd⟩:=scalarChartBounds z δ hδ hsmall hz
  have hp:0<qScalar z:=by linarith
  let d:ℝ:=if j=k then 1 else 0
  have hd0:0≤d:=by unfold d;split <;> norm_num
  have hd1:d≤1:=by unfold d;split <;> norm_num
  have he:qScalarDD z j k+d=d*(qScalar z-1)/qScalar z-z j*z k/(qScalar z)^3:=by
    unfold qScalarDD
    change -d/qScalar z-z j*z k/(qScalar z)^3+d=_
    field_simp [hp.ne']
    ring
  change |qScalarDD z j k+d|≤_
  rw [he]
  have h1:|d*(qScalar z-1)/qScalar z|≤6*δ^2:=by
    rw [abs_div,abs_mul,abs_of_nonneg hd0,abs_of_nonneg hp.le]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hd1 (abs_nonneg (qScalar z-1))]
  have h2:|z j*z k/(qScalar z)^3|≤8*δ^2:=by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity:0≤qScalar z^3)]
    have hmul:|z j| * |z k|≤δ^2:=by
      simpa [pow_two] using (mul_le_mul (hz j) (hz k) (abs_nonneg _) hδ)
    have hden:(1/8:ℝ)≤qScalar z^3:=by
      have hh:((1/2:ℝ)^3)≤qScalar z^3:=pow_le_pow_left₀ (by norm_num) hl 3
      norm_num at hh ⊢
      exact hh
    apply (div_le_iff₀ (by positivity:qScalar z^3>0)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hden (sq_nonneg δ)]
  exact (abs_sub _ _).trans (by linarith)

end
end XuGap.ActualFrameSqrtChart851
#print axioms XuGap.ActualFrameSqrtChart851.actualScalarD
#print axioms XuGap.ActualFrameSqrtChart851.actualScalarDD
#print axioms XuGap.ActualFrameSqrtChart851.actualScalarFirstPrice
#print axioms XuGap.ActualFrameSqrtChart851.actualScalarSecondPrice
