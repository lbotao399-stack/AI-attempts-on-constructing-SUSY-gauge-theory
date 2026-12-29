import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix Polynomial
variable {ι:Type*}[Fintype ι][DecidableEq ι]
/-- Exact polynomial derivative of the finite determinant at the
identity, no diagonalization and no choice of a moving source basis. -/
theorem originalShortDetIdentityDeriv851 (A:Matrix ι ι ℂ):
    HasDerivAt (fun z:ℂ=>(1+z•A).det) (Matrix.trace A) 0:=by
  let p:ℂ[X]:=Matrix.det (1+(X:ℂ[X])•A.map C)
  have hp:=p.hasDerivAt 0
  have hcoef:p.derivative.eval 0=Matrix.trace A:=Matrix.derivative_det_one_add_X_smul A
  rw [hcoef] at hp
  have hfun:(fun z:ℂ=>p.eval z)=(fun z:ℂ=>(1+z•A).det):=by
    funext z
    unfold p
    rw [Matrix.eval_det]
    congr 1
    ext i j
    rw [Matrix.matPolyEquiv_eval]
    simp [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.map_apply]
    split_ifs <;> simp [mul_comm]
  rw [hfun] at hp
  exact hp
/-- Jacobi derivative on the fixed target at an invertible original
matrix, using exact relative determinant factorization. -/
theorem originalShortDetAffineDerivZero851 (G D:Matrix ι ι ℂ)(hG:IsUnit G.det):
    HasDerivAt (fun z:ℂ=>(G+z•D).det) (G.det*Matrix.trace (G⁻¹*D)) 0:=by
  have h:=(originalShortDetIdentityDeriv851 (G⁻¹*D)).const_mul G.det
  have hfun:(fun z:ℂ=>G.det*(1+z•(G⁻¹*D)).det)=(fun z:ℂ=>(G+z•D).det):=by
    funext z
    rw [←Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hG,one_mul]
  rw [hfun] at h
  exact h
/-- Actual affine target path, complex derivative before restriction
to the real positive Gram segment. -/
theorem originalShortDetAffineDeriv851 (G D:Matrix ι ι ℂ)(t:ℂ)(hG:IsUnit (G+t•D).det):
    HasDerivAt (fun z:ℂ=>(G+z•D).det)
      ((G+t•D).det*Matrix.trace ((G+t•D)⁻¹*D)) t:=by
  have h:=originalShortDetAffineDerivZero851 (G+t•D) D hG
  have h0:HasDerivAt (fun z:ℂ=>((G+t•D)+(z-t)•D).det)
      (((G+t•D).det*Matrix.trace ((G+t•D)⁻¹*D))*1) t:=by
    have hi:HasDerivAt (fun z:ℂ=>z-t) 1 t:=by simpa using (hasDerivAt_id t).sub_const t
    simpa [Function.comp_def] using h.comp_of_eq t hi (by simp)
  have he:(fun z:ℂ=>((G+t•D)+(z-t)•D).det)=(fun z:ℂ=>(G+z•D).det):=by
    funext z
    congr 1
    rw [sub_smul]
    abel
  rw [he,mul_one] at h0
  exact h0
/-- For the real positive segment the derivative of the real logarithm
of its determinant is the real part of the same inverse trace. -/
theorem originalShortLogDetAffineDeriv851 (G D:Matrix ι ι ℂ)(t:ℝ)
    (hpos:0<((G+(t:ℂ)•D).det).re)(hreal:((G+(t:ℂ)•D).det).im=0):
    HasDerivAt (fun x:ℝ=>Real.log ((G+(x:ℂ)•D).det).re)
      (Matrix.trace ((G+(t:ℂ)•D)⁻¹*D)).re t:=by
  have hne:(G+(t:ℂ)•D).det≠0:=by
    intro hz
    rw [hz,Complex.zero_re] at hpos
    exact (lt_irrefl _ hpos)
  have h:=(originalShortDetAffineDeriv851 G D (t:ℂ) (isUnit_iff_ne_zero.mpr hne)).real_of_complex
  have hl:=(Real.hasDerivAt_log hpos.ne').comp t h
  convert hl using 1
  rw [Complex.mul_re,hreal,zero_mul,sub_zero,←mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]
#print axioms originalShortDetIdentityDeriv851
#print axioms originalShortDetAffineDerivZero851
#print axioms originalShortDetAffineDeriv851
#print axioms originalShortLogDetAffineDeriv851
end
end XuGap.NativeSchwartz
