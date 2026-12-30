import OriginalActualHeldDeterminantDerivative432
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual differentiated selected covariance score (Spin Gaussian
(4)) in the SAME held chart. C is the original C[I,I], Q its exact
inverse, Z the true held-coordinate substitution. The finite
normalization and precision enter once. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualHeldInverseQuadraticScore432
open OriginalActualHeldDeterminantDerivative432
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem matrix_mul_curve_entry {A B:ℝ→Matrix I I ℝ} {A' B':Matrix I I ℝ} {x:ℝ}
    (hA:∀ i j,HasDerivAt (fun t=>A t i j) (A' i j) x)
    (hB:∀ i j,HasDerivAt (fun t=>B t i j) (B' i j) x) (i j:I):
    HasDerivAt (fun t=>(A t*B t) i j) ((A' *B x+A x*B') i j) x:=by
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun a _=>(hA i a).mul (hB a j))

theorem actual_inverse_derivative {C Q:ℝ→Matrix I I ℝ} {C' Q':Matrix I I ℝ} {x:ℝ}
    (hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x)
    (hQ:∀ i j,HasDerivAt (fun t=>Q t i j) (Q' i j) x)
    (hinv:∀ᶠ t in 𝓝 x,C t*Q t=1) (hq:Q x*C x=1):
    Q'= -(Q x*C'*Q x):=by
  have hz:C'*Q x+C x*Q'=0:=by
    ext i j
    have h:=matrix_mul_curve_entry hC hQ i j
    have he:(fun t:ℝ=>(C t*Q t) i j)=ᶠ[𝓝 x](fun _=> (1:Matrix I I ℝ) i j):=
      hinv.mono (fun t ht=>by change (C t*Q t) i j=(1:Matrix I I ℝ) i j; rw [ht])
    exact h.unique ((hasDerivAt_const x ((1:Matrix I I ℝ) i j)).congr_of_eventuallyEq he)
  have hmul:=congrArg (fun A:Matrix I I ℝ=>Q x*A) hz
  rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,hq,Matrix.one_mul,Matrix.mul_zero] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

def qform (Q:Matrix I I ℝ) (z:I→ℝ):ℝ:=∑ i,∑ j,z i*Q i j*z j

def qdot (Q Q':Matrix I I ℝ) (z z':I→ℝ):ℝ:=
  ∑ i,∑ j,(z' i*Q i j*z j+z i*Q' i j*z j+z i*Q i j*z' j)

omit [DecidableEq I] in
theorem qform_curve_derivative {Q:ℝ→Matrix I I ℝ} {Z:ℝ→I→ℝ}
    {Q':Matrix I I ℝ} {Z':I→ℝ} {x:ℝ}
    (hQ:∀ i j,HasDerivAt (fun t=>Q t i j) (Q' i j) x)
    (hZ:∀ i,HasDerivAt (fun t=>Z t i) (Z' i) x):
    HasDerivAt (fun t=>qform (Q t) (Z t)) (qdot (Q x) Q' (Z x) Z') x:=by
  unfold qform qdot
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h:=((hZ i).mul (hQ i j)).mul (hZ j)
  have he:Z' i*Q x i j*Z x j + Z x i*Q' i j*Z x j+Z x i*Q x i j*Z' j=
      (Z' i*Q x i j+Z x i*Q' i j)*Z x j+Z x i*Q x i j*Z' j:=by ring
  rw [he]
  exact h

def heldLogDensity (a:ℂ) (C Q:ℝ→Matrix I I ℝ) (Z:ℝ→I→ℝ) (t:ℝ):ℂ:=
  (-1/2:ℂ)*(Real.log (C t).det:ℂ)-a*(qform (Q t) (Z t):ℂ)

def heldDensity (κ a:ℂ) (C Q:ℝ→Matrix I I ℝ) (Z:ℝ→I→ℝ) (t:ℝ):ℂ:=
  κ*Complex.exp (heldLogDensity a C Q Z t)

def heldScore (a:ℂ) (Q C':Matrix I I ℝ) (z z':I→ℝ):ℂ:=
  (-1/2:ℂ)*((Matrix.trace (Q*C'):ℝ):ℂ)-a*(qdot Q (-(Q*C'*Q)) z z':ℂ)

theorem actual_held_score (κ a:ℂ) {C Q:ℝ→Matrix I I ℝ} {Z:ℝ→I→ℝ}
    {C' Q':Matrix I I ℝ} {Z':I→ℝ} {x:ℝ}
    (hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x)
    (hQ:∀ i j,HasDerivAt (fun t=>Q t i j) (Q' i j) x)
    (hZ:∀ i,HasDerivAt (fun t=>Z t i) (Z' i) x)
    (hinv:∀ᶠ t in 𝓝 x,C t*Q t=1) (hcq:C x*Q x=1) (hqc:Q x*C x=1)
    (hdet:(C x).det≠0):
    HasDerivAt (heldDensity κ a C Q Z)
      (heldDensity κ a C Q Z x*heldScore a (Q x) C' (Z x) Z') x:=by
  have hq:=actual_inverse_derivative hC hQ hinv hqc
  have hl:HasDerivAt (fun t=>Real.log (C t).det) (Matrix.trace (Q x*C')) x:=by
    have h:=(actual_det_score C (Q x) C' x hcq hC).log hdet
    simpa [hdet] using h
  have hquad:=qform_curve_derivative hQ hZ
  rw [hq] at hquad
  have hscore:HasDerivAt (heldLogDensity a C Q Z) (heldScore a (Q x) C' (Z x) Z') x:=by
    change HasDerivAt (fun t=> (-1/2:ℂ)*(Real.log (C t).det:ℂ)-a*(qform (Q t) (Z t):ℂ))
      ((-1/2:ℂ)*((Matrix.trace (Q x*C'):ℝ):ℂ)-a*(qdot (Q x) (-(Q x*C'*Q x)) (Z x) Z':ℂ)) x
    exact (hl.ofReal_comp.const_mul (-1/2:ℂ)).sub (hquad.ofReal_comp.const_mul a)
  have hfinal:=(hscore.cexp).const_mul κ
  change HasDerivAt (fun t=>κ*Complex.exp (heldLogDensity a C Q Z t))
    ((κ*Complex.exp (heldLogDensity a C Q Z x))*heldScore a (Q x) C' (Z x) Z') x
  rw [mul_assoc]
  exact hfinal

end XuGap.OriginalActualHeldInverseQuadraticScore432
#print axioms XuGap.OriginalActualHeldInverseQuadraticScore432.matrix_mul_curve_entry
#print axioms XuGap.OriginalActualHeldInverseQuadraticScore432.actual_inverse_derivative
#print axioms XuGap.OriginalActualHeldInverseQuadraticScore432.qform_curve_derivative
#print axioms XuGap.OriginalActualHeldInverseQuadraticScore432.actual_held_score
