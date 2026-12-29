import XuGap.ActualStationaryForceMarked948
import XuGap.ActualStationaryWordCommutator948

/-! Actual normalized chord-square cubic force coefficient.
On the original unitary word U, chord price is norm²(U−1)/2.
At flat, its degree-three term is cross(sum, second/2).
A force variation in independent log slots has the exact coefficient
below, including both mixed orderings. -/
noncomputable section
namespace XuGap.ActualStationaryChordForce948
open XuGap.NativePTransitions947 XuGap.ActualStationaryQuaternionMean948
open XuGap.ActualStationaryForceMarked948

theorem cross_poly (a b c d e:Mat) (t:ℝ) :
    cross (a+t • b) (c+t • d+t^2 • e)=cross a c+
      t*(cross b c+cross a d)+t^2*(cross a e+cross b d)+t^3*cross b e := by
  unfold cross
  simp only [Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem chord_defect_exact (a b:Mat) (t:ℝ) :
    squareNorm (t • a+t^2 • b)/2=
      t^2*squareNorm a/2+t^3*cross a b+t^4*squareNorm b/2 := by
  unfold squareNorm cross
  simp only [Fin.sum_univ_two,Complex.normSq_apply,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def cubic (p:List Mat):ℝ := cross p.sum (commList p)/2

def markedCubic (p:List Slot):ℝ :=
  (cross (markSum p).2 (commJet p).1+cross (markSum p).1 (commJet p).2.1)/2

theorem cubic_mark_exact (p:List Slot) (t:ℝ) :
    cubic (p.map (fun a=>a.1+t • a.2)) =
      cross (markSum p).1 (commJet p).1/2+t*markedCubic p+
      t^2*(cross (markSum p).1 (commJet p).2.2+cross (markSum p).2 (commJet p).2.1)/2+
      t^3*cross (markSum p).2 (commJet p).2.2/2 := by
  rw [cubic,markSum_eval,commJet_eval,cross_poly,markedCubic]
  ring

end XuGap.ActualStationaryChordForce948
end
#print axioms XuGap.ActualStationaryChordForce948.chord_defect_exact
#print axioms XuGap.ActualStationaryChordForce948.cubic_mark_exact
