import XuGap.ActualStationaryAntiHermitianChord948

/-! One literal cubic coefficient matching the actual ordered path
second derivative, with antihermitian tangent constraint. -/
noncomputable section
namespace XuGap.ActualStationaryChordMatch948
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.ActualStationaryQuaternionMean948
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryWordCommutator948
open XuGap.ActualStationaryForceMarked948 XuGap.ActualStationaryChordForce948
open XuGap.ActualStationaryAntiHermitianChord948

theorem commList_eq (p:List Mat) : commList p=pairComm p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp [commList,pairComm,br,ih]

theorem cross_add_right (a b c:Mat) : cross a (b+c)=cross a b+cross a c := by
  unfold cross
  simp only [Fin.sum_univ_two,Matrix.add_apply,Complex.add_re,Complex.add_im]
  ring

theorem cross_smul_right (a b:Mat) (r:ℝ) : cross a (r • b)=r*cross a b := by
  unfold cross
  simp only [Fin.sum_univ_two,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem actual_chord_cubic (p:List Mat) (h:p.sumᴴ= -p.sum) :
    cross (first p 0) ((1/2:ℝ) • second p 0)=cubic p := by
  rw [first_zero,coeff_two,cross_add_right,cross_smul_right,cross_smul_right,cross_square_zero _ h,
    cubic,commList_eq]
  ring

end XuGap.ActualStationaryChordMatch948
end
#print axioms XuGap.ActualStationaryChordMatch948.actual_chord_cubic
