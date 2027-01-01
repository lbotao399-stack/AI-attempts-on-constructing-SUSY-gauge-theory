import B7FiniteMassKernelProjectionLimit432

/-! Exact singular massless contact as first original vacuum mass
coefficient times the local chiral trace of the true zero-mode
projection, with no endpoint division. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux Filter Set
open scoped Matrix Topology BigOperators
variable {n:ℕ}[NeZero n]

theorem singular_complex_mass_slope (D:Op n)(hz:oldMassVacComplex D 0=0):
    Tendsto (fun m:ℝ=>oldMassVacComplex D (m:ℂ)/(m:ℂ))
      (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 (oldMassVacSlope D)):=by
  have ht:Tendsto (fun m:ℝ=>(m:ℂ)) (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioc (0:ℝ) 1) (a:=0))
    · filter_upwards [eventually_mem_nhdsWithin] with m hm
      have hh:0<m:=hm.1
      simpa using hh.ne'
  simpa [Function.comp_def,slope_def_field,hz] using (oldMassVac_hasDeriv D).tendsto_slope.comp ht

theorem localPlusTrace_continuous (x:Site n):Continuous (fun M:Op n=>localPlusTrace M x):=by
  unfold localPlusTrace
  apply continuous_finsetSum _;intro b _
  fun_prop

theorem exact_singular_plus_trace_limit (D P:Op n)(x:Site n)(c:ℂ)(f:ℝ→ℂ)
    (hp:P*P=P)(hDP:D*P=0)(hPD:P*D=0)(hU:IsUnit (D+P))
    (hmass:∀m:ℝ,0<m→m≤1→IsUnit (oldMassAffine D m))
    (hz:oldMassVacComplex D 0=0)(hf:Continuous f)
    (h:∀m:ℝ,0<m→m≤1→f m=oldMassVacComplex D (m:ℂ)*c*localPlusTrace (oldMassAffine D m)⁻¹ x):
    f 0=oldMassVacSlope D*c*localPlusTrace P x:=by
  have hcl:(0:ℝ)∈closure (Set.Ioc (0:ℝ) 1):=by
    rw [closure_Ioc (by norm_num : (0:ℝ)≠1)]
    norm_num
  letI:NeBot (𝓝[Set.Ioc (0:ℝ) 1] 0):=mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htrace: Tendsto (fun m:ℝ=>localPlusTrace ((m:ℂ) • (oldMassAffine D m)⁻¹) x)
      (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 (localPlusTrace P x)):=
    (localPlusTrace_continuous x).continuousAt.tendsto.comp (mass_inverse_projection_limit D P hp hDP hPD hU hmass)
  have ht:Tendsto (fun m:ℝ=>oldMassVacComplex D (m:ℂ)/(m:ℂ)*c*localPlusTrace ((m:ℂ) • (oldMassAffine D m)⁻¹) x)
      (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 (oldMassVacSlope D*c*localPlusTrace P x)):=
    ((singular_complex_mass_slope D hz).mul tendsto_const_nhds).mul htrace
  have he:∀ᶠ m : ℝ in 𝓝[Set.Ioc (0:ℝ) 1] 0,
      oldMassVacComplex D (m:ℂ)/(m:ℂ)*c*localPlusTrace ((m:ℂ) • (oldMassAffine D m)⁻¹) x=f m:=by
    filter_upwards [eventually_mem_nhdsWithin] with m hm
    have hm0:(m:ℂ)≠0:=by exact_mod_cast hm.1.ne'
    rw [h m hm.1 hm.2,localPlusTrace_smul]
    field_simp [hm0] <;> ring
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (ht.congr' he)

theorem actual_P_overlap_normal (U:Config n)(β:ℝ)(h:Magnetic.gaugeDensity β U≠0):
    star (Magnetic.overlap U)*Magnetic.overlap U=Magnetic.overlap U*star (Magnetic.overlap U):=by
  unfold Magnetic.overlap
  rw [star_smul,star_add,star_one,star_mul,actual_chir_star,(fluxUnitary n β U h).1]
  rw [show star (1/2:ℂ)=1/2 by norm_num]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]
  simp only [mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,mul_one,(fluxUnitary n β U h).2]
  rw [←mul_assoc (polarity (Magnetic.wilsonH U)) (polarity (Magnetic.wilsonH U)) chir,(fluxUnitary n β U h).2,one_mul,actual_chir_sq]
  abel

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.exact_singular_plus_trace_limit
#print axioms B7ActualOldOriginalObsGauge.actual_P_overlap_normal
