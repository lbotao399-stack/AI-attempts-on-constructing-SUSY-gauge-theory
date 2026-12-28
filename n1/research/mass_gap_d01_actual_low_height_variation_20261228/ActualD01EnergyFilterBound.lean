import XuGap.ActualD01SpectralProjection
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01EnergyFilterBound
noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexOrder
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualD01NativeInverse ActualD01SpectralProjection
variable {n:ℕ} [NeZero n]
theorem energy_centered_identity (U:Config n) (hu:IsUnit (overlap U)):
    inverseEnergy U*centeredInverse U=star (overlap U)-inverseEnergy U := by
  obtain ⟨hl,hr⟩:=inverse_two_sided _ hu
  unfold inverseEnergy centeredInverse
  rw [mul_sub,mul_one,mul_assoc,hr,mul_one]
theorem energy_centered_square (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)):
    star (inverseEnergy U*centeredInverse U)*(inverseEnergy U*centeredInverse U)=
      inverseEnergy U-inverseEnergy U*inverseEnergy U := by
  let H:=inverseEnergy U
  let D:=overlap U
  have hn:star D*D=D*star D:=actual_overlap_normal β U h
  have hh:star H=H:=by dsimp [H,inverseEnergy]; rw [star_mul,star_star]
  have hc:D+star D=H+H:=by dsimp [H,D,inverseEnergy]; rw [actual_overlap_circle β U h]; module
  rw [energy_centered_identity U hu]
  change star (star D-H)*(star D-H)=H-H*H
  rw [star_sub,star_star,hh]
  have hDH:D*H=H*D:=by change D*(star D*D)=(star D*D)*D; rw [←mul_assoc,←hn]
  calc
    _=D*star D-(D*H+H*star D)+H*H:=by noncomm_ring
    _=H-H*(D+star D)+H*H:=by rw [←hn,hDH,mul_add]; rfl
    _=_:=by rw [hc]; noncomm_ring
theorem energy_height_square (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ):
    star (inverseEnergy U*centeredInverse U*heightProjection U c)*
      (inverseEnergy U*centeredInverse U*heightProjection U c)=
        (((c^2-c^4:ℝ):ℂ)) • heightProjection U c := by
  let H:=inverseEnergy U
  let K:=centeredInverse U
  let E:=heightProjection U c
  have hE:E*E=E:=energyMask_idempotent U _
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hHE:H*E=((c^2:ℝ):ℂ) • E:=height_energy U c
  have hK:star (H*K)*(H*K)=H-H*H:=energy_centered_square β U h hu
  change star (H*K*E)*(H*K*E)=_
  rw [star_mul,hEs]
  calc
    _=E*(star (H*K)*(H*K))*E:=by noncomm_ring
    _=E*(H-H*H)*E:=by rw [hK]
    _=E*(H*E)-E*(H*(H*E)):=by noncomm_ring
    _=E*(((c^2:ℝ):ℂ) • E)-E*(H*(((c^2:ℝ):ℂ) • E)):=by rw [hHE]
    _=(((c^2:ℝ):ℂ) • E)-(((c^2:ℝ):ℂ) • (E*(H*E))):=by rw [mul_smul_comm,hE,mul_smul_comm,mul_smul_comm]
    _=(((c^2:ℝ):ℂ) • E)-(((c^2:ℝ):ℂ) • (((c^2:ℝ):ℂ) • E)):=by rw [hHE,mul_smul_comm,hE]
    _=_:=by rw [smul_smul,←sub_smul]; congr 1; push_cast; ring
theorem projection_norm_le (E:Op n) (he:E*E=E) (hs:star E=E):‖E‖≤1 := by
  have hh:=Matrix.l2_opNorm_conjTranspose_mul_self E
  change ‖star E*E‖=‖E‖*‖E‖ at hh
  rw [hs,he] at hh
  nlinarith [norm_nonneg E]
theorem height_centered_energy_norm (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ) (hc:0≤c) (hc1:c≤1):
    ‖inverseEnergy U*centeredInverse U*heightProjection U c‖≤c := by
  let S:=inverseEnergy U*centeredInverse U*heightProjection U c
  let E:=heightProjection U c
  have hE:‖E‖≤1:=projection_norm_le E (energyMask_idempotent U _) (energyMask_selfadjoint U _)
  have hh:=Matrix.l2_opNorm_conjTranspose_mul_self S
  change ‖star S*S‖=‖S‖*‖S‖ at hh
  rw [energy_height_square β U h hu c,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith [mul_nonneg (sq_nonneg c) (show 0≤1-c^2 by nlinarith)])] at hh
  have hbound:(c^2-c^4) * ‖E‖≤c^2:=by
    calc
      _≤(c^2-c^4)*1:=mul_le_mul_of_nonneg_left hE (by nlinarith [mul_nonneg (sq_nonneg c) (show 0≤1-c^2 by nlinarith)])
      _≤c^2:=by nlinarith [sq_nonneg (c^2)]
  change ‖S‖≤c
  nlinarith [norm_nonneg S]
#print axioms energy_centered_identity
#print axioms energy_centered_square
#print axioms energy_height_square
#print axioms projection_norm_le
#print axioms height_centered_energy_norm
end
end XuGap.ActualD01EnergyFilterBound
