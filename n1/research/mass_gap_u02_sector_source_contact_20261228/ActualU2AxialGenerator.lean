import XuGap.ActualU2AdmittedSkew
import Mathlib.Tactic.NoncommRing
namespace XuGap.ActualU2AxialGenerator
noncomputable section
open scoped Matrix
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2GWAlgebra ActualU2AdmittedSkew
variable {n:ℕ} [NeZero n]
def axialGenerator (U:Config n) : Op n := chir*(1-overlap U)
theorem axial_charge_adjoint (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    (axialGenerator U)ᵀ*charge=charge*((1-overlap U)*chir) := by
  have hc : (chir:Op n)ᵀ*charge=charge*chir := by
    rw [chir_transpose,charge_eq]
    simp only [mul_neg,neg_mul]
    rw [←mul_assoc,chir_J_commute,mul_assoc]
  unfold axialGenerator
  rw [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,mul_assoc,hc,
    ←mul_assoc,sub_mul,one_mul,actual_overlap_charge_bilinear β U h]
  noncomm_ring
theorem actual_massless_axial_invariance (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    (axialGenerator U)ᵀ*(charge*overlap U)+(charge*overlap U)*axialGenerator U=0 := by
  rw [←mul_assoc,axial_charge_adjoint β U h]
  unfold axialGenerator
  simp only [mul_assoc]
  rw [←mul_add]
  have hh : (1-overlap U)*chir*overlap U+overlap U*(chir*(1-overlap U))=0 := by
    calc
      _ = chir*overlap U+overlap U*chir-(overlap U*chir*overlap U+overlap U*chir*overlap U) := by noncomm_ring
      _ = 0 := by rw [actual_overlap_GW β U h,sub_self]
  rw [←mul_assoc (1-overlap U),hh,mul_zero]
theorem actual_massive_axial_breaking (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    (axialGenerator U)ᵀ*majoranaMatrix U m+majoranaMatrix U m*axialGenerator U =
      (2*(m:ℂ)) • (charge*(1-overlap U)*chir*(1-overlap U)) := by
  let D:=overlap U
  let X:=axialGenerator U
  have h0 : Xᵀ*(charge*D)+(charge*D)*X=0 := actual_massless_axial_invariance β U h
  have h1 : Xᵀ*charge+charge*X=(2:ℂ) • (charge*(1-D)*chir*(1-D)) := by
    rw [show Xᵀ*charge=charge*((1-D)*chir) from axial_charge_adjoint β U h]
    change charge*((1-D)*chir)+charge*(chir*(1-D))=_
    have hGW : chir*D+D*chir=D*chir*D+D*chir*D := actual_overlap_GW β U h
    have h2 : (1-D)*chir+chir*(1-D)=(1-D)*chir*(1-D)+(1-D)*chir*(1-D) := by
      linear_combination (norm := noncomm_ring) hGW
    rw [←mul_add,h2,mul_add]
    simp [two_smul,one_smul,mul_assoc]
  change Xᵀ*(charge*((m:ℂ) • 1+((1-m:ℝ):ℂ) • D))+(charge*((m:ℂ) • 1+((1-m:ℝ):ℂ) • D))*X=_
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one]
  rw [add_add_add_comm,←smul_add,←smul_add,h0,h1,smul_zero,add_zero,smul_smul,mul_comm (m:ℂ) 2]
#print axioms axial_charge_adjoint
#print axioms actual_massless_axial_invariance
#print axioms actual_massive_axial_breaking
end
end XuGap.ActualU2AxialGenerator
