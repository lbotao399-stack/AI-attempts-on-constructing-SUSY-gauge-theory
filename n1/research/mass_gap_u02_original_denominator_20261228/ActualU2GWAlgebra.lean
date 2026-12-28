import XuGap.ActualU1PolaritySpectralU01
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2GWAlgebra
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1PolaritySpectralU01 ActualU1AdmittedPolarityU01
open ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
variable {n:ℕ} [NeZero n]

theorem actual_chir_star : star (chir (n:=n))=chir := by
  unfold chir
  rw [liftSpin_star,grading_star]
theorem actual_chir_sq : chir (n:=n)*chir=1 := by
  unfold chir
  rw [liftSpin_mul,grading_sq,liftSpin_one]

theorem actual_polarity_square (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    polarity (wilsonH U)*polarity (wilsonH U)=1 := by
  let W := (actual_wilson_hermitian U).eigenvectorUnitary
  have hVL : star W.val*W.val=1 := W.property.1
  have hVR : W.val*star W.val=1 := W.property.2
  rw [actual_polarity_is_spectral_sign β U h,spec_mul _ hVL,←spec_one _ hVR]
  apply congrArg (spec W.val)
  funext i
  by_cases hi:0<(actual_wilson_hermitian U).eigenvalues i <;> simp [hi]

theorem actual_polarity_star (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    star (polarity (wilsonH U))=polarity (wilsonH U) := by
  rw [actual_polarity_is_spectral_sign β U h]
  unfold spec
  simp only [star_mul,star_star]
  rw [show star (Matrix.diagonal (fun i:Slot n => ((if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1 :ℝ):ℂ)))=
    Matrix.diagonal (fun i:Slot n => ((if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1 :ℝ):ℂ)) by
      ext i j; by_cases hij:i=j <;> simp [Matrix.star_eq_conjTranspose,hij,eq_comm]]
  rw [mul_assoc]

theorem actual_overlap_star (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    star (overlap U)=chir*overlap U*chir := by
  unfold overlap
  rw [star_smul,star_add,star_one,star_mul,actual_chir_star,actual_polarity_star β U h]
  rw [show star (1/2:ℂ)=1/2 by norm_num]
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul]
  rw [actual_chir_sq,←mul_assoc,actual_chir_sq,one_mul]

theorem actual_overlap_GW (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    chir*overlap U+overlap U*chir=overlap U*chir*overlap U+overlap U*chir*overlap U := by
  unfold overlap
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]
  simp only [mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,mul_one,
    actual_polarity_square β U h]
  module

theorem actual_overlap_normal (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    star (overlap U)*overlap U=overlap U*star (overlap U) := by
  unfold overlap
  rw [star_smul,star_add,star_one,star_mul,actual_chir_star,actual_polarity_star β U h]
  rw [show star (1/2:ℂ)=1/2 by norm_num]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]
  simp only [mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,mul_one,
    actual_polarity_square β U h]
  rw [←mul_assoc (polarity (wilsonH U)) (polarity (wilsonH U)) chir,actual_polarity_square β U h,one_mul,actual_chir_sq]
  abel

theorem actual_overlap_circle (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    star (overlap U)*overlap U=(1/2:ℂ) • (overlap U+star (overlap U)) := by
  unfold overlap
  rw [star_smul,star_add,star_one,star_mul,actual_chir_star,actual_polarity_star β U h]
  rw [show star (1/2:ℂ)=1/2 by norm_num]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]
  simp only [mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,mul_one,
    actual_polarity_square β U h]
  module

#print axioms actual_chir_star
#print axioms actual_chir_sq
#print axioms actual_polarity_square
#print axioms actual_polarity_star
#print axioms actual_overlap_star
#print axioms actual_overlap_GW
#print axioms actual_overlap_normal
#print axioms actual_overlap_circle
end
end XuGap.ActualU2GWAlgebra
