import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace XuGap.NativePairScalarGram947
noncomputable section
open scoped Matrix BigOperators

def gram4 (a d:ℝ) (b c:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![(a:ℂ),0,b,c;
     0,(a:ℂ),-star c,star b;
     star b,-c,(d:ℂ),0;
     star c,b,0,(d:ℂ)]

theorem gram4_trace_re (a d:ℝ) (b c:ℂ):
    (Matrix.trace (gram4 a d b c)).re/2=a+d:=by
  simp [gram4,Matrix.trace,Fin.sum_univ_four,Complex.add_re]; ring

theorem gram4_trace_im (a d:ℝ) (b c:ℂ):
    (Matrix.trace (gram4 a d b c)).im=0:=by
  simp [gram4,Matrix.trace,Fin.sum_univ_four,Complex.add_im]

theorem gram4_product_trace_re (a d a' d':ℝ) (b c b' c':ℂ):
    (Matrix.trace (gram4 a d b c*gram4 a' d' b' c')).re/2=
      a*a'+d*d'+2*(star b*b'+star c*c').re:=by
  simp [gram4,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,Complex.star_def,
    Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]; ring

theorem gram4_product_trace_im (a d a' d':ℝ) (b c b' c':ℂ):
    (Matrix.trace (gram4 a d b c*gram4 a' d' b' c')).im=0:=by
  simp [gram4,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,Complex.star_def,
    Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]; ring

end
end XuGap.NativePairScalarGram947
#print axioms XuGap.NativePairScalarGram947.gram4_trace_re
#print axioms XuGap.NativePairScalarGram947.gram4_trace_im
#print axioms XuGap.NativePairScalarGram947.gram4_product_trace_re
#print axioms XuGap.NativePairScalarGram947.gram4_product_trace_im
