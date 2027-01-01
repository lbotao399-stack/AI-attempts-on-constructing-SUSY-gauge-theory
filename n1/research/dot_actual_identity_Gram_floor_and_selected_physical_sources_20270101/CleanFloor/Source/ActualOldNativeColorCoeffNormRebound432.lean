import OriginalActualNativePathJetPrice851
import XuGap.ActualU1AdjointAlgebraU01

namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
theorem actualOldMatEntryNorm432(A:Mat2)(i j:Fin 2):‖A i j‖≤‖A‖:=by
  let x:EuclideanSpace ℂ (Fin 2):=PiLp.single 2 j 1
  let y:EuclideanSpace ℂ (Fin 2):=(EuclideanSpace.equiv (Fin 2) ℂ).symm (A *ᵥ x)
  have hx:‖x‖=1:=by simp [x]
  have h:=Matrix.l2_opNorm_mulVec A x
  have hi:=PiLp.norm_apply_le y i
  have hy:y i=A i j:=by
    change (A *ᵥ ⇑x) i=A i j
    simp [x,Matrix.mulVec_single_one]
  rw [hy] at hi
  exact hi.trans (by simpa [y,hx] using h)

theorem actualOldColorCoeffNorm432(A:Mat2)(c:Fin 3):|colorCoeff A c|≤‖A‖:=by
  have hre:∀i j,|(A i j).re|≤‖A‖:=fun i j=>
    (Complex.abs_re_le_norm _).trans (actualOldMatEntryNorm432 A i j)
  have him:∀i j,|(A i j).im|≤‖A‖:=fun i j=>
    (Complex.abs_im_le_norm _).trans (actualOldMatEntryNorm432 A i j)
  rcases colorCoeff_formula A with ⟨h0,h1,h2⟩
  fin_cases c
  · change |colorCoeff A 0|≤‖A‖
    rw [h0,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    have hh:=abs_add_le (A 0 1).im (A 1 0).im
    linarith [him 0 1,him 1 0]
  · change |colorCoeff A 1|≤‖A‖
    rw [h1,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    have hh:=abs_sub (A 0 1).re (A 1 0).re
    linarith [hre 0 1,hre 1 0]
  · change |colorCoeff A 2|≤‖A‖
    rw [h2,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    have hh:=abs_sub (A 0 0).im (A 1 1).im
    linarith [him 0 0,him 1 1]
end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldColorCoeffNorm432
