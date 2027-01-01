import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Original Spin Gaussian (4), determinant part. An actual selected
held-coordinate covariance curve is differentiated in its literal
matrix entries. Jacobi's formula is obtained via the exact affine
tangent and the finite determinant polynomial; no independent
logarithmic score is postulated. -/
noncomputable section
open Matrix Polynomial
open scoped BigOperators
namespace XuGap.OriginalActualHeldDeterminantDerivative432
variable {I:Type*} [Fintype I] [DecidableEq I]

def detTangent (A B:Matrix I I ℝ):ℝ :=
  ∑ σ:Equiv.Perm I, ((Equiv.Perm.sign σ:ℤ):ℝ) *
    (∑ i:I,(∏ j∈Finset.univ.erase i,A (σ j) j)*B (σ i) i)

theorem det_curve_derivative (C:ℝ→Matrix I I ℝ) (C':Matrix I I ℝ) (x:ℝ)
    (h:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x):
    HasDerivAt (fun t=>(C t).det) (detTangent (C x) C') x:=by
  rw [show (fun t=>(C t).det)=(fun t=>∑ σ:Equiv.Perm I,
      ((Equiv.Perm.sign σ:ℤ):ℝ)*∏ i:I,C t (σ i) i) by
        funext t; exact Matrix.det_apply' (C t)]
  unfold detTangent
  apply HasDerivAt.fun_sum
  intro σ _
  have hp:=HasDerivAt.fun_finsetProd (u:=(Finset.univ:Finset I))
    (f:=fun i t=>C t (σ i) i) (f':=fun i=>C' (σ i) i) (fun i _=>h (σ i) i)
  simpa only [smul_eq_mul] using hp.const_mul (((Equiv.Perm.sign σ:ℤ):ℝ))

theorem det_identity_affine_derivative (M:Matrix I I ℝ):
    HasDerivAt (fun t:ℝ=>(1+t • M).det) (Matrix.trace M) 0:=by
  let p:ℝ[X]:=Matrix.det (1+(Polynomial.X:ℝ[X]) • M.map Polynomial.C)
  have hd:=p.hasDerivAt (0:ℝ)
  have hpoly:(fun t:ℝ=>p.eval t)=(fun t:ℝ=>(1+t • M).det):=by
    funext t
    change (Polynomial.evalRingHom t) (Matrix.det (1+(Polynomial.X:ℝ[X]) • M.map Polynomial.C))=_
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij:i=j
    · simp [hij]
      ring
    · simp [hij]
      ring
  rw [hpoly,show p.derivative.eval 0=Matrix.trace M from Matrix.derivative_det_one_add_X_smul M] at hd
  exact hd

theorem affine_det_derivative (A Q B:Matrix I I ℝ) (hAQ:A*Q=1):
    HasDerivAt (fun t:ℝ=>(A+t • B).det) (A.det*Matrix.trace (Q*B)) 0:=by
  have hh:(fun t:ℝ=>(A+t • B).det)=(fun t:ℝ=>A.det*(1+t • (Q*B)).det):=by
    funext t
    rw [←Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,hAQ,Matrix.one_mul]
  rw [hh]
  exact (det_identity_affine_derivative (Q*B)).const_mul A.det

theorem actual_det_score (C:ℝ→Matrix I I ℝ) (Q C':Matrix I I ℝ) (x:ℝ)
    (hCQ:C x*Q=1) (h:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x):
    HasDerivAt (fun t=>(C t).det) ((C x).det*Matrix.trace (Q*C')) x:=by
  have hActual:=det_curve_derivative C C' x h
  have hAffine:∀ i j,HasDerivAt (fun t:ℝ=>(C x+t • C') i j) (C' i j) 0:=by
    intro i j
    change HasDerivAt (fun t:ℝ=>C x i j+t*C' i j) (C' i j) 0
    exact (hasDerivAt_mul_const (x:=(0:ℝ)) (C' i j)).const_add (C x i j)
  have hA:=det_curve_derivative (fun t:ℝ=>C x+t • C') C' 0 hAffine
  have he:detTangent (C x) C'=(C x).det*Matrix.trace (Q*C'):=by
    simpa using hA.unique (affine_det_derivative (C x) Q C' hCQ)
  rwa [he] at hActual

end XuGap.OriginalActualHeldDeterminantDerivative432
#print axioms XuGap.OriginalActualHeldDeterminantDerivative432.det_curve_derivative
#print axioms XuGap.OriginalActualHeldDeterminantDerivative432.det_identity_affine_derivative
#print axioms XuGap.OriginalActualHeldDeterminantDerivative432.affine_det_derivative
#print axioms XuGap.OriginalActualHeldDeterminantDerivative432.actual_det_score
