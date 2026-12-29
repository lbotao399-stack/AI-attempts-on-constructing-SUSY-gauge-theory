import XuGap.ActualStationaryChordForce948

/-! Antihermitian tangent removes precisely the symmetric square
from the cubic actual chord price, not the ordered commutator. -/
noncomputable section
namespace XuGap.ActualStationaryAntiHermitianChord948
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.ActualStationaryQuaternionMean948

theorem cross_square_zero (A:Mat) (h:Aᴴ= -A) : cross A (A*A)=0 := by
  have h00 := congrArg (fun B:Mat=>(B 0 0).re) h
  have h11 := congrArg (fun B:Mat=>(B 1 1).re) h
  have h01r:=congrArg (fun B:Mat=>(B 0 1).re) h
  have h01i:=congrArg (fun B:Mat=>(B 0 1).im) h
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] at h00 h11 h01r h01i
  have e0 : (A 0 0).re=0 := by linarith
  have e1 : (A 1 1).re=0 := by linarith
  have er : (A 1 0).re= -(A 0 1).re := h01r
  have ei : (A 1 0).im= (A 0 1).im := by linarith
  unfold cross
  simp only [Fin.sum_univ_two,Matrix.mul_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,e0,e1,er,ei]
  ring

end XuGap.ActualStationaryAntiHermitianChord948
end
#print axioms XuGap.ActualStationaryAntiHermitianChord948.cross_square_zero
