import B7FiniteNormalKernelProjection432
import B7ActualOldMassVacEndpointSlope432

/-! A massive inverse times m converges to the true finite zero-mode
projection. This is not a uniform estimate in volume or gauge. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Filter Set
open scoped Matrix Topology
variable {n:ℕ}[NeZero n]

def oldMassAffine (D:Op n)(m:ℝ):Op n:=(m:ℂ) • 1+((1-m:ℝ):ℂ) • D

theorem oldMassAffine_continuous (D:Op n):Continuous (oldMassAffine D):=by unfold oldMassAffine;fun_prop

theorem mass_inverse_projection_identity (D P:Op n)(m:ℝ)
    (hp:P*P=P)(hDP:D*P=0)(hPD:P*D=0)
    (hM:IsUnit (oldMassAffine D m))(hE:IsUnit (oldMassAffine (D+P) m)):
    (m:ℂ) • (oldMassAffine D m)⁻¹=P+(m:ℂ) • ((oldMassAffine (D+P) m)⁻¹*(1-P)):=by
  let M:=oldMassAffine D m
  let E:=oldMassAffine (D+P) m
  have hm:M*P=(m:ℂ) • P:=by
    unfold M oldMassAffine;simp [add_mul,smul_mul_assoc,hDP]
  have hpe:P*E=P:=by
    unfold E oldMassAffine
    simp only [mul_add,mul_smul_comm,mul_one,hPD,hp,zero_add,Complex.ofReal_sub,Complex.ofReal_one]
    module
  have hEe:E*E⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hE)
  have hMm:M⁻¹*M=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hpei:P*E⁻¹=P:=by
    calc
      _=(P*E)*E⁻¹:=congrArg (·*E⁻¹) hpe.symm
      _=_:=by rw [mul_assoc,hEe,mul_one]
  have he:M=E-((1-m:ℝ):ℂ) • P:=by
    unfold E M oldMassAffine
    simp only [smul_add]
    module
  have hME:M*(E⁻¹*(1-P))=1-P:=by
    rw [←mul_assoc,he,sub_mul,smul_mul_assoc,hEe,hpei,sub_mul,one_mul,smul_mul_assoc,mul_sub,mul_one,hp,sub_self,smul_zero,sub_zero]
  have hmain:M*(P+(m:ℂ) • (E⁻¹*(1-P)))=(m:ℂ) • 1:=by
    rw [mul_add,hm,mul_smul_comm,hME]
    module
  have hh:=congrArg (M⁻¹*·) hmain
  rw [←mul_assoc,hMm,one_mul,mul_smul_comm,mul_one] at hh
  exact hh.symm

theorem mass_inverse_projection_limit (D P:Op n)
    (hp:P*P=P)(hDP:D*P=0)(hPD:P*D=0)(hU:IsUnit (D+P))
    (hmass:∀m:ℝ,0<m→m≤1→IsUnit (oldMassAffine D m)):
    Tendsto (fun m:ℝ=>(m:ℂ) • (oldMassAffine D m)⁻¹)
      (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 P):=by
  let E:=oldMassAffine (D+P)
  have hE0:E 0=D+P:=by simp [E,oldMassAffine]
  have hc:Continuous E:=oldMassAffine_continuous _
  have hd:(E 0).det≠0:=by rw [hE0];exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hinv:ContinuousAt (fun m=> (E m)⁻¹) (0:ℝ):=
    (continuousAt_matrix_inv (E 0) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hd)).comp hc.continuousAt
  have ht:ContinuousAt (fun m:ℝ=>P+(m:ℂ) • ((E m)⁻¹*(1-P))) 0:=
    continuous_const.continuousAt.add (Complex.continuous_ofReal.continuousAt.smul (hinv.mul continuous_const.continuousAt))
  have hlim:Tendsto (fun m:ℝ=>P+(m:ℂ) • ((E m)⁻¹*(1-P))) (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 P):=by
    simpa using ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioc (0:ℝ) 1) (a:=0))
  have he:∀ᶠ m in 𝓝[Set.Ioc (0:ℝ) 1] 0,(E m).det≠0:=
    (hc.matrix_det.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin,he] with m hm hmE
  exact (mass_inverse_projection_identity D P m hp hDP hPD (hmass m hm.1 hm.2)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hmE))).symm

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.mass_inverse_projection_limit
