import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

/-! The exact finite (1,1),(1,i) imaginary-ray calculation
underlying actualHalfOuterHermitian for two actual reflected
word rows. This scalar calculation itself has no heavy physical
imports; the actual period positivity supplies its four inputs. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Complex
open scoped ComplexConjugate

theorem actualHalfRayHermitianScalar (a b c d : ℂ)
    (ha : a.im=0) (hd : d.im=0)
    (h1 : (a+b+c+d).im=0)
    (hI : (a+I*b-I*c+d).im=0) :
    conj c=b := by
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,ha,hd,zero_mul,one_mul,
    add_zero,zero_add] at h1 hI
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfRayHermitianScalar
