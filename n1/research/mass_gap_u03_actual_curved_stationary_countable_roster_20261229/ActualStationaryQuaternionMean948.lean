import XuGap.ActualStationaryPredictorRow948

/-! Original nearest unit-quaternion mean: exact order-two Taylor
normalization at the flat identity. The normalized coefficient is
not replaced by a linear convolution or arbitrary mean. -/
noncomputable section
namespace XuGap.ActualStationaryQuaternionMean948
open scoped BigOperators
open XuGap.NativePTransitions947

def squareNorm (A:Mat) : ℝ := (∑ i:Fin 2,∑ j:Fin 2,Complex.normSq (A i j))/2

def cross (A B:Mat) : ℝ := (∑ i:Fin 2,∑ j:Fin 2,
  ( (A i j).re*(B i j).re + (A i j).im*(B i j).im))/2

theorem squareNorm_id : squareNorm (1:Mat)=1 := by
  norm_num [squareNorm,Fin.sum_univ_two,Matrix.one_apply]

def firstNorm (A:Mat):ℝ := 2*cross 1 A
def secondNorm (A B:Mat):ℝ := squareNorm A+2*cross 1 B
theorem squareNorm_quadratic (A B : Mat) (t : ℝ) :
    squareNorm (1+t • A+t^2 • B) =
    1+t*firstNorm A+t^2*secondNorm A B+2*t^3*cross A B+t^4*squareNorm B := by
  unfold firstNorm secondNorm squareNorm cross
  simp only [Fin.sum_univ_two,Complex.normSq_apply,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  norm_num [Matrix.one_apply]
  ring

def n1 (A:Mat):ℝ := -(firstNorm A)/2
def n2 (A B:Mat):ℝ := 3*(firstNorm A)^2/8-secondNorm A B/2

theorem normalizer_coefficients (A B:Mat) :
    firstNorm A+2*n1 A=0 ∧
    secondNorm A B+2*n1 A*firstNorm A+2*n2 A B+(n1 A)^2=0 := by
  constructor <;> simp only [n1,n2] <;> ring

def mean1 (A:Mat):Mat := A+n1 A • (1:Mat)
def mean2 (A B:Mat):Mat := B+n1 A • A+n2 A B • (1:Mat)

theorem mean1_tangent (A:Mat) (hA:cross 1 A=0) : mean1 A=A := by
  simp [mean1,n1,firstNorm,hA]

theorem mean2_tangent (A B:Mat) (hA:cross 1 A=0) :
    mean2 A B=B-((squareNorm A+2*cross 1 B)/2) • (1:Mat) := by
  unfold mean2 n1 n2 firstNorm secondNorm
  simp [hA,sub_eq_add_neg,neg_div]

end XuGap.ActualStationaryQuaternionMean948
end
#print axioms XuGap.ActualStationaryQuaternionMean948.squareNorm_id
#print axioms XuGap.ActualStationaryQuaternionMean948.normalizer_coefficients
#print axioms XuGap.ActualStationaryQuaternionMean948.mean1_tangent
#print axioms XuGap.ActualStationaryQuaternionMean948.mean2_tangent

#print axioms XuGap.ActualStationaryQuaternionMean948.squareNorm_quadratic
