import ActualPauliRadialJacobian

/-! True normalized single-link Pauli exponential-coordinate Haar law.
The Jacobian is derived from actual spherical Haar and radial
change of variables, not supplied as a hypothesis. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Real MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
set_option maxHeartbeats 1000000

def hemiDensity (b:P3) : ℝ≥0∞ := ENNReal.ofReal (1/(2*Real.pi^2*hemiRoot b))
def pauliHaarDensity (x:P3) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sinc (pauliRadius x))^2/(2*Real.pi^2))

theorem pauliHaarDensity_continuous : Continuous pauliHaarDensity := by
  exact ENNReal.continuous_ofReal.comp (((Real.continuous_sinc.comp pauliRadius_continuous).pow 2).div_const _)

theorem pauliHaarDensity_at_zero : pauliHaarDensity 0=ENNReal.ofReal (1/(2*Real.pi^2)) := by
  simp [pauliHaarDensity,(pauliRadius_zero_iff (0:P3)).mpr rfl]

theorem lieOpenBall_measurable : MeasurableSet lieOpenBall :=
  measurableSet_lt pauliRadius_continuous.measurable measurable_const

theorem liePunctured_measurable : MeasurableSet liePunctured :=
  (measurableSet_lt measurable_const pauliRadius_continuous.measurable).inter lieOpenBall_measurable

theorem vectorPunctured_measurable : MeasurableSet vectorPunctured :=
  (measurableSet_lt measurable_const pauliRadius_continuous.measurable).inter
    (measurableSet_lt bSq_continuous.measurable measurable_const)

theorem hemiRoot_radialMap (x:P3) (hx:x∈liePunctured) :
    hemiRoot (radialMap x)=Real.cos (pauliRadius x) := by
  have hcos : 0<Real.cos (pauliRadius x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  unfold hemiRoot
  rw [←pauliRadius_sq,radialMap_radius x hx]
  have he : 1-Real.sin (pauliRadius x)^2=Real.cos (pauliRadius x)^2 := by
    linarith [Real.sin_sq_add_cos_sq (pauliRadius x)]
  rw [he,Real.sqrt_sq hcos.le]

/-- Exact Lebesgue density after the physical radial transformation.
Every measurable subset of the punctured Pauli half-ball is covered. -/
theorem radial_image_hemisphere_density (B:Set P3) (hB:MeasurableSet B)
    (hSub:B⊆liePunctured) :
    ((volume.restrict bBall).withDensity hemiDensity) (radialMap '' B)=
      ∫⁻ x in B,pauliHaarDensity x := by
  have hD (x:P3) (hx:x∈B) :=
    (radialMap_hasFDeriv x (hSub hx).1).hasFDerivWithinAt (s:=B)
  have hInj := radialMap_injOn.mono hSub
  have hImage := measurable_image_of_fderivWithin hB hD hInj
  have hB2 : radialMap '' B⊆bBall := by
    rintro _ ⟨x,hx,rfl⟩
    exact (radialMap_mem_range x (hSub hx)).2
  rw [withDensity_apply _ hImage,Measure.restrict_restrict hImage,Set.inter_eq_left.mpr hB2]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ:=(volume:Measure P3)) hB hD hInj]
  apply setLIntegral_congr_fun hB
  intro x hx
  have hp := hSub hx
  have hcos : 0<Real.cos (pauliRadius x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1,Real.pi_pos],hp.2⟩
  change ENNReal.ofReal |(radialDeriv x).det| *ENNReal.ofReal (1/(2*Real.pi^2*hemiRoot (radialMap x)))=
    ENNReal.ofReal ((Real.sinc (pauliRadius x))^2/(2*Real.pi^2))
  rw [radialDeriv_det x hp.1,hemiRoot_radialMap x hp,
    abs_of_nonneg (mul_nonneg hcos.le (sq_nonneg _)),
    ←ENNReal.ofReal_mul (mul_nonneg hcos.le (sq_nonneg _)),Real.sinc_of_ne_zero hp.1.ne']
  congr 1
  field_simp [hcos.ne', Real.pi_ne_zero]

/-- Actual inverse of the physical hemisphere radial map, with zero
sent to zero. The quotient is the standard real totalized division. -/
def radialInverse (b:P3) : P3 :=
  fun i=> (Real.arcsin (pauliRadius b)/pauliRadius b)*b i

theorem radialInverse_measurable : Measurable radialInverse := by
  apply measurable_pi_lambda
  intro i
  exact ((Real.continuous_arcsin.measurable.comp pauliRadius_continuous.measurable).div
    pauliRadius_continuous.measurable).mul (measurable_pi_apply i)

theorem radialInverse_radialMap (x:P3) (hx:x∈liePunctured) :
    radialInverse (radialMap x)=x := by
  have hr := radialMap_radius x hx
  have hs : Real.arcsin (Real.sin (pauliRadius x))=pauliRadius x :=
    Real.arcsin_sin (by linarith [hx.1,Real.pi_pos]) hx.2.le
  have hsin : Real.sin (pauliRadius x)≠0 :=
    (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))).ne'
  funext i
  unfold radialInverse
  rw [hr,hs]
  unfold radialMap
  field_simp [hsin,hx.1.ne']

theorem radialInverse_in_range (b:P3) (hb:b∈vectorPunctured) :
    radialInverse b∈liePunctured ∧ radialMap (radialInverse b)=b := by
  have hb' : b∈radialMap '' liePunctured := by rwa [radialMap_image]
  obtain ⟨x,hx,rfl⟩ := hb'
  rw [radialInverse_radialMap x hx]
  exact ⟨hx,rfl⟩

theorem inverse_preimage_punctured (B:Set P3) :
    radialInverse ⁻¹' B∩vectorPunctured=radialMap '' (B∩liePunctured) := by
  ext b
  constructor
  · rintro ⟨hb,hp⟩
    have h := radialInverse_in_range b hp
    exact ⟨radialInverse b,⟨hb,h.1⟩,h.2⟩
  · rintro ⟨x,⟨hB,hp⟩,rfl⟩
    exact ⟨by change radialInverse (radialMap x)∈B; rwa [radialInverse_radialMap x hp],
      radialMap_mem_range x hp⟩

def physicalPauliLog (g:Paper.SU2) : P3 := radialInverse (physicalVectorPart g)

theorem physicalPauliLog_measurable : Measurable physicalPauliLog :=
  radialInverse_measurable.comp physicalVectorPart_measurable

/-- Whole positive hemisphere expressed as actual normalized Pauli
Lie-coordinate measure, including the origin of Lebesgue measure zero. -/
theorem actual_SU2_pauli_haar_density :
    Measure.map physicalPauliLog (Paper.haar.restrict positiveHemisphere)=
      (volume.restrict lieOpenBall).withDensity pauliHaarDensity := by
  have hball : MeasurableSet bBall := measurableSet_lt bSq_continuous.measurable measurable_const
  change Measure.map (radialInverse∘physicalVectorPart) (Paper.haar.restrict positiveHemisphere)=_
  rw [←Measure.map_map radialInverse_measurable physicalVectorPart_measurable,
    actual_SU2_hemisphere_density]
  change Measure.map radialInverse ((volume.restrict bBall).withDensity hemiDensity)=_
  let M : Measure P3 := (volume.restrict bBall).withDensity hemiDensity
  have hAC : M ≪ (volume:Measure P3) :=
    (withDensity_absolutelyContinuous _ _).trans (Measure.restrict_le_self.absolutelyContinuous)
  have hNZ : ∀ᵐ b ∂(volume:Measure P3), b≠0 := by
    rw [ae_iff]
    simp
  have hNonzero : ∀ᵐ b ∂M,b≠0 := hAC.ae_le hNZ
  have hInball : ∀ᵐ b ∂M,b∈bBall :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hball)
  have hInPunctured : ∀ᵐ b ∂M,b∈vectorPunctured := by
    filter_upwards [hNonzero,hInball] with b hn hb
    exact ⟨lt_of_le_of_ne (pauliRadius_nonneg b) (fun h=>hn ((pauliRadius_zero_iff b).mp h.symm)),hb⟩
  ext B hB
  change Measure.map radialInverse M B=((volume.restrict lieOpenBall).withDensity pauliHaarDensity) B
  rw [Measure.map_apply radialInverse_measurable hB,
    withDensity_apply _ hB,Measure.restrict_restrict hB]
  have e : M (radialInverse ⁻¹' B)=M (radialInverse ⁻¹' B∩vectorPunctured) := by
    apply measure_congr
    filter_upwards [hInPunctured] with b hb
    apply propext
    change b ∈ radialInverse ⁻¹' B ↔ b ∈ radialInverse ⁻¹' B ∧ b∈vectorPunctured
    exact ⟨fun h=>⟨h,hb⟩,And.left⟩
  rw [e,inverse_preimage_punctured]
  change ((volume.restrict bBall).withDensity hemiDensity) (radialMap '' (B∩liePunctured))=_
  rw [radial_image_hemisphere_density _ (hB.inter liePunctured_measurable) inter_subset_right]
  apply congrArg (fun m:Measure P3=>∫⁻ x,pauliHaarDensity x ∂m)
  apply Measure.restrict_congr_set
  filter_upwards [hNZ] with x hn
  have hp : 0<pauliRadius x := lt_of_le_of_ne (pauliRadius_nonneg x)
    (fun h=>hn ((pauliRadius_zero_iff x).mp h.symm))
  apply propext
  change (x∈B ∧ 0<pauliRadius x ∧ pauliRadius x<Real.pi/2) ↔
    (x∈B ∧ pauliRadius x<Real.pi/2)
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hp,h.2⟩⟩

/-- The pulled-back coordinate is exactly the true CFC principal
Hermitian logarithm in the project's small-chord domain. -/
theorem physicalPauliLog_principal (g:Paper.SU2) (hg:Paper.size g<1) :
    g∈positiveHemisphere ∧
    physicalPauliLog g=pauliRead ((principalHermitian g:selfAdjoint Mat2):Mat2) := by
  let A : Mat2 := principalHermitian g
  let x := pauliRead A
  have hA : pauliMat x=A :=
    pauliMat_read (principalHermitian g).property (principalHermitian_traceless g hg)
  have hr : pauliRadius x<Real.pi/2 := by
    rw [←pauliMat_norm,hA]
    exact principalHermitian_small g hg
  have he : g.val=qMatrix (WithLp.toLp 2
      ![Real.cos (pauliRadius x),Real.sinc (pauliRadius x)*x 0,
        Real.sinc (pauliRadius x)*x 1,Real.sinc (pauliRadius x)*x 2]) := by
    rw [←pauliMat_exp_qMatrix,hA]
    exact (principalLog_exp g (hg.trans (by norm_num))).symm
  have hq := congrArg qCoord he
  rw [qCoord_qMatrix] at hq
  have hq0 : (qCoord g.val) 0=Real.cos (pauliRadius x) := by
    rw [hq]; rfl
  have hb : physicalVectorPart g=radialMap x := by
    rw [radialMap_sinc]
    unfold physicalVectorPart
    rw [hq]
    funext i
    fin_cases i <;> rfl
  have hPositive : g∈positiveHemisphere := by
    change 0<(qCoord g.val) 0
    rw [hq0]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pauliRadius_nonneg x,Real.pi_pos],hr⟩
  refine ⟨hPositive,?_⟩
  change radialInverse (physicalVectorPart g)=x
  rw [hb]
  by_cases hz:pauliRadius x=0
  · have hx := (pauliRadius_zero_iff x).mp hz
    rw [hx]
    funext i
    simp [radialInverse,radialMap]
  · exact radialInverse_radialMap x ⟨lt_of_le_of_ne (pauliRadius_nonneg x) (Ne.symm hz),hr⟩

end
end Step17Source.Occupied.HardTwo
