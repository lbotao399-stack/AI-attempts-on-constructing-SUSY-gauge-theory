import B7ActualOldOriginalAPPlusTrace432

/-! Literal massive GW circle, in a polynomial form avoiding division by m.
Multiplication by the true massive inverses yields the exact local energy
identity used to isolate the contact term. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_massive_circle_generic (D:Op n)(m:ℝ)
    (hD:star D*D=(1/2:ℂ) • (D+star D)):
    let M:Op n:=(m:ℂ) • (1:Op n)+((1-m:ℝ):ℂ) • D
    (((1+m:ℝ):ℂ) • (M+star M))=(2:ℂ) • (star M*M+(m:ℂ) • (1:Op n)):=by
  dsimp only
  have hs (t:ℝ):star (t:ℂ)=(t:ℂ):=Complex.conj_ofReal t
  simp only [star_add,star_smul,star_one,hs,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
  rw [hD]
  push_cast
  module

theorem actual_P_overlap_circle (U:Config n)(β:ℝ)(h:Magnetic.gaugeDensity β U≠0):
    star (Magnetic.overlap U)*Magnetic.overlap U=(1/2:ℂ) • (Magnetic.overlap U+star (Magnetic.overlap U)):=by
  have hV:star (chir*polarity (Magnetic.wilsonH U))*(chir*polarity (Magnetic.wilsonH U))=1:=by
    rw [star_mul,(fluxUnitary n β U h).1,actual_chir_star,mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,(fluxUnitary n β U h).2]
  let V:Op n:=chir*polarity (Magnetic.wilsonH U)
  change star ((1/2:ℂ) • (1+V))*((1/2:ℂ) • (1+V))=
    (1/2:ℂ) • (((1/2:ℂ) • (1+V))+star ((1/2:ℂ) • (1+V)))
  simp only [star_smul,star_add,star_one,mul_smul_comm,smul_mul_assoc,add_mul,mul_add,one_mul,mul_one,smul_smul]
  rw [hV,show star (1/2:ℂ)=1/2 by norm_num]
  module

theorem actual_inverse_energy_circle (M:Op n)(m:ℝ)(hu:IsUnit M)
    (h:(((1+m:ℝ):ℂ) • (M+star M))=(2:ℂ) • (star M*M+(m:ℂ) • (1:Op n))):
    (((1+m:ℝ):ℂ) • (M⁻¹+star M⁻¹))=(2:ℂ) • ((1:Op n)+(m:ℂ) • (star M⁻¹*M⁻¹)):=by
  let R:Op n:=M⁻¹
  have hMR:M*R=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hRM:star R*star M=1:=by rw [←star_mul,hMR,star_one]
  have he:=congrArg (fun X:Op n=>star R*X*R) h
  change star R*(((1+m:ℝ):ℂ) • (M+star M))*R=
    star R*((2:ℂ) • (star M*M+(m:ℂ) • (1:Op n)))*R at he
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one] at he
  rw [mul_assoc (star R) M R,hMR,mul_one,hRM,one_mul,←mul_assoc (star R) (star M) M,hRM,one_mul,hMR] at he
  change (((1+m:ℝ):ℂ) • (R+star R))=(2:ℂ) • ((1:Op n)+(m:ℂ) • (star R*R))
  rw [add_comm R (star R)]
  exact he

theorem actual_A_inverse_energy_circle (U:Config n)(β m:ℝ)(h:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    (((1+m:ℝ):ℂ) • ((massive U m)⁻¹+star (massive U m)⁻¹))=
      (2:ℂ) • ((1:Op n)+(m:ℂ) • (star (massive U m)⁻¹*(massive U m)⁻¹)):=by
  apply actual_inverse_energy_circle _ m (actual_A_massive_inverse β m U h hm hm1).1
  exact actual_massive_circle_generic _ m (actual_overlap_circle β U h)

theorem actual_P_inverse_energy_circle (U:Config n)(β m:ℝ)(h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    (((1+m:ℝ):ℂ) • ((Magnetic.massive U m)⁻¹+star (Magnetic.massive U m)⁻¹))=
      (2:ℂ) • ((1:Op n)+(m:ℂ) • (star (Magnetic.massive U m)⁻¹*(Magnetic.massive U m)⁻¹)):=by
  apply actual_inverse_energy_circle _ m (actual_P_massive_inverse β m U h hm hm1).1
  exact actual_massive_circle_generic _ m (actual_P_overlap_circle U β h)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_inverse_energy_circle
#print axioms B7ActualOldOriginalObsGauge.actual_P_inverse_energy_circle
