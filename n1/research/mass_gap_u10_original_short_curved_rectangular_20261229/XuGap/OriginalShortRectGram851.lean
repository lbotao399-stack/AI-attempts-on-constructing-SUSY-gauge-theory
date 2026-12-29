import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
omit [DecidableEq J] in
/-- Actual compressed inverse extended into the original ambient
projected input domain, on the same fixed rectangular target. C A=P
and P A†=A† express exactly that domain, not an independent fit. -/
theorem originalShortRectGramInverse851 (A:Matrix I J ℂ)(C:Matrix J I ℂ)
    (P:Matrix J J ℂ)(U:Matrix I I ℂ)
    (hCA:C*A=P)(hP:P*Aᴴ=Aᴴ)(hGU:(A*Aᴴ)*U=1):
    C=Aᴴ*U:=by
  calc
    C=C*1:=(Matrix.mul_one C).symm
    _=C*((A*Aᴴ)*U):=by rw [hGU]
    _=((C*A)*Aᴴ)*U:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hCA,hP]
omit [Fintype I] [DecidableEq I] [DecidableEq J] in
/-- Exact actual fixed-target Gram perturbation with data from the same
original rectangular compression (no moving-domain inverse difference). -/
theorem originalShortRectGramDiff851 (A A0:Matrix I J ℂ):
    A*Aᴴ-A0*A0ᴴ=(A-A0)*Aᴴ+A0*(Aᴴ-A0ᴴ):=by
  rw [Matrix.sub_mul,Matrix.mul_sub]
  abel
/-- Two exact fixed-target inverse sides suffice. Original inverse
resolvent difference used before the projected M/Eh/Ep comparisons. -/
theorem originalShortRectInvDiff851 (G G0 U U0:Matrix I I ℂ)
    (hUG:U*G=1)(hG0U0:G0*U0=1):
    U-U0=U*(G0-G)*U0:=by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc U G0 U0,hG0U0,hUG,Matrix.mul_one,Matrix.one_mul]
omit [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- Same ambient Gram representation gives the literal difference of
compressed inverses, with one changed row or one changed Gram factor. -/
theorem originalShortRectCompDiff851 (A A0:Matrix I J ℂ)(U U0:Matrix I I ℂ):
    Aᴴ*U-A0ᴴ*U0=(Aᴴ-A0ᴴ)*U+A0ᴴ*(U-U0):=by
  rw [Matrix.sub_mul,Matrix.mul_sub]
  abel
#print axioms originalShortRectGramInverse851
#print axioms originalShortRectGramDiff851
#print axioms originalShortRectInvDiff851
#print axioms originalShortRectCompDiff851
end
end XuGap.NativeSchwartz
