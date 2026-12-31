import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
noncomputable section
namespace ActualMeasuredForestCycle432
open scoped Matrix BigOperators
open Complex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01

def cycleMat : Mat2 := !![(1+I)/2,(1+I)/2;(-1+I)/2,(1-I)/2]

theorem cycleUnitary : cycleMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [cycleMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

theorem cycleDet : cycleMat.det = 1 := by
  apply Complex.ext <;>
    norm_num [cycleMat, Matrix.det_fin_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

def cycleTurn : SU2 := ⟨⟨cycleMat,cycleUnitary⟩,cycleDet⟩
def cycleColor : Fin 3 → Fin 3 := ![2,0,1]

theorem cycleFund : fundamental cycleTurn = cycleMat := rfl

theorem cycleConj (b : Fin 3) :
    fundamental cycleTurn * colorBasis b * star (fundamental cycleTurn) =
    colorBasis (cycleColor b) := by
  rw [cycleFund]
  fin_cases b
  · change cycleMat * colorBasis 0 * star cycleMat = colorBasis 2
    rw [colorBasis_zero,colorBasis_two]
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [cycleMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply,
        Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.div_re, Complex.div_im]
  · change cycleMat * colorBasis 1 * star cycleMat = colorBasis 0
    rw [colorBasis_one,colorBasis_zero]
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [cycleMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply,
        Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.div_re, Complex.div_im]
  · change cycleMat * colorBasis 2 * star cycleMat = colorBasis 1
    rw [colorBasis_two,colorBasis_one]
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [cycleMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply,
        Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.div_re, Complex.div_im]

theorem cycleAdjoint (a b : Fin 3) :
    adMatrix cycleTurn a b = if a = cycleColor b then 1 else 0 := by
  change (adjColor cycleTurn a b : ℂ) = _
  rw [adjColor_eq_colorCoeff,cycleConj,colorCoeff_basis]
  by_cases h : a = cycleColor b <;> simp [h]

#print axioms cycleUnitary
#print axioms cycleDet
#print axioms cycleConj
#print axioms cycleAdjoint
end ActualMeasuredForestCycle432
