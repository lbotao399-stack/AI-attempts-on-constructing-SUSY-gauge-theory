import XuGap.ActualU2GWAlgebra
import Mathlib.Tactic.NoncommRing
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01NativeInverse
noncomputable section
open scoped Matrix
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
variable {n:ℕ} [NeZero n]
def centeredInverse (U:Config n):Op n:=(overlap U)⁻¹-1
def inverseEnergy (U:Config n):Op n:=star (overlap U)*overlap U
theorem inverse_two_sided (D:Op n) (h:IsUnit D):
    D⁻¹*D=1 ∧ D*D⁻¹=1 :=
  ⟨Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp h),
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp h)⟩
theorem inverse_circle (D T:Op n) (hl:T*D=1) (hr:D*T=1)
    (hc:D+star D=star D*D+star D*D):T+star T=1+1 := by
  have hls:star D*star T=1:=by simpa only [star_mul,star_one] using congrArg star hl
  have hrs:star T*star D=1:=by simpa only [star_mul,star_one] using congrArg star hr
  calc
    T+star T=star T*(D+star D)*T:=by
      calc
        _ = star T*(D*T)+(star T*star D)*T:=by rw [hr,hrs,mul_one,one_mul,add_comm]
        _ = _ := by noncomm_ring
    _ = star T*(star D*D+star D*D)*T:=by rw [hc]
    _ = (star T*star D)*(D*T)+(star T*star D)*(D*T):=by noncomm_ring
    _ = 1+1:=by rw [hrs,hr,one_mul]
theorem actual_inverse_circle (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)):
    (overlap U)⁻¹+star ((overlap U)⁻¹)=1+1 := by
  obtain ⟨hl,hr⟩:=inverse_two_sided _ hu
  apply inverse_circle _ _ hl hr
  rw [actual_overlap_circle β U h]
  module
theorem actual_centered_antihermitian (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)):
    star (centeredInverse U)= -centeredInverse U := by
  unfold centeredInverse
  rw [star_sub,star_one,neg_sub]
  have hh:=actual_inverse_circle β U h hu
  calc
    star ((overlap U)⁻¹)-1 = ((overlap U)⁻¹+star ((overlap U)⁻¹))-1-(overlap U)⁻¹:=by abel
    _ = 1-(overlap U)⁻¹:=by rw [hh]; abel
theorem inverse_chir_conjugate (D T Γ:Op n) (hl:T*D=1) (hr:D*T=1)
    (hΓ:Γ*Γ=1) (hc:star D=Γ*D*Γ):star T=Γ*T*Γ := by
  have hls:star D*star T=1:=by simpa only [star_mul,star_one] using congrArg star hl
  have hrs:star T*star D=1:=by simpa only [star_mul,star_one] using congrArg star hr
  have hh:star D*(Γ*T*Γ)=1:=by
    rw [hc]
    calc
      (Γ*D*Γ)*(Γ*T*Γ)=Γ*D*(Γ*Γ)*T*Γ:=by simp only [mul_assoc]
      _=1:=by rw [hΓ,mul_one,mul_assoc Γ D T,hr,mul_one,hΓ]
  calc
    star T=star T*(star D*(Γ*T*Γ)):=by rw [hh,mul_one]
    _=Γ*T*Γ:=by rw [←mul_assoc,hrs,one_mul]
theorem actual_centered_chiral_odd (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)):
    chir*centeredInverse U*chir= -centeredInverse U := by
  obtain ⟨hl,hr⟩:=inverse_two_sided _ hu
  have hh:=inverse_chir_conjugate _ _ _ hl hr actual_chir_sq (actual_overlap_star β U h)
  rw [←actual_centered_antihermitian β U h hu,centeredInverse,star_sub,star_one,mul_sub,sub_mul,mul_one,actual_chir_sq,hh]
theorem actual_centered_positive_inverse_energy (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)):
    star (centeredInverse U)*centeredInverse U+1=
      star ((overlap U)⁻¹)*(overlap U)⁻¹ := by
  unfold centeredInverse
  rw [star_sub,star_one]
  have hh:=actual_inverse_circle β U h hu
  calc
    _ = star ((overlap U)⁻¹)*(overlap U)⁻¹ - ((overlap U)⁻¹+star ((overlap U)⁻¹))+(1+1):=by noncomm_ring
    _ = _ := by rw [hh]; abel
theorem actual_energy_inverse (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)):
    (inverseEnergy U) * (star ((overlap U)⁻¹)*(overlap U)⁻¹)=1 := by
  obtain ⟨hl,hr⟩:=inverse_two_sided _ hu
  let D:=overlap U
  let T:=D⁻¹
  have hs:star D*star T=1:=by simpa only [star_mul,star_one] using congrArg star hl
  have hh:T+star T=1+1:=actual_inverse_circle β U h hu
  have ht:star T=(1+1)-T:=by
    rw [←hh]
    abel
  have hc:star T*T=T*star T:=by rw [ht]; noncomm_ring
  change (star D*D)*(star T*T)=1
  rw [hc]
  calc
    _=star D*(D*T)*star T:=by noncomm_ring
    _=1:=by rw [hr,mul_one,hs]
#print axioms inverse_two_sided
#print axioms inverse_circle
#print axioms actual_inverse_circle
#print axioms actual_centered_antihermitian
#print axioms inverse_chir_conjugate
#print axioms actual_centered_chiral_odd
#print axioms actual_centered_positive_inverse_energy
#print axioms actual_energy_inverse
end
end XuGap.ActualD01NativeInverse
