import ActualHemisphereCone

/-! Exact true positive-hemisphere density in the three actual
quaternion/Pauli vector coordinates, derived by cone Jacobian
and genuine normalized sphere law. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
open Classical Real MeasureTheory Set Metric intervalIntegral
open scoped BigOperators ENNReal Topology Pointwise

def splitCone : P4 ≃ᵐ ℝ×P3 :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>ℝ) 0

theorem splitCone_preserving : MeasurePreserving splitCone :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) 0

theorem splitCone_at (x : P4) : splitCone x=(x 0,tail3 x) := by
  rfl

theorem coneDomain_preimage (B : Set P3) :
    coneDomain B=splitCone ⁻¹' (Ioo (0:ℝ) 1 ×ˢ (B∩bBall)) := by
  ext x
  rw [Set.mem_preimage,splitCone_at]
  rfl

theorem cone_lintegral_split (B : Set P3) :
    (∫⁻ x in coneDomain B,ENNReal.ofReal ((x 0)^3/coneRoot x))=
      ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ (B∩bBall),ENNReal.ofReal (p.1^3/hemiRoot p.2) := by
  let f : ℝ×P3→ℝ≥0∞ := fun p=>ENNReal.ofReal (p.1^3/hemiRoot p.2)
  rw [coneDomain_preimage]
  have he : (fun x : P4=>ENNReal.ofReal ((x 0)^3/coneRoot x))=f∘splitCone := by
    funext x
    rfl
  rw [he]
  exact splitCone_preserving.setLIntegral_comp_preimage_emb splitCone.measurableEmbedding f _

theorem radial_cone_integral :
    ∫⁻ r in Ioo (0:ℝ) 1,ENNReal.ofReal (r^3)=ENNReal.ofReal (1/4) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [←ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_pow 3).1]
  · rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le _

theorem cone_lintegral_factored (B : Set P3) (hB : MeasurableSet B) :
    (∫⁻ p in Ioo (0:ℝ) 1 ×ˢ (B∩bBall),ENNReal.ofReal (p.1^3/hemiRoot p.2)) =
      ENNReal.ofReal (1/4)*(∫⁻ b in B∩bBall,ENNReal.ofReal (1/hemiRoot b)) := by
  have hBall : MeasurableSet bBall := measurableSet_lt bSq_continuous.measurable measurable_const
  have he : (∫⁻ p in Ioo (0:ℝ) 1 ×ˢ (B∩bBall),ENNReal.ofReal (p.1^3/hemiRoot p.2)) =
      ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ (B∩bBall),
        ENNReal.ofReal (p.1^3)*ENNReal.ofReal (1/hemiRoot p.2) := by
    apply setLIntegral_congr_fun (measurableSet_Ioo.prod (hB.inter hBall))
    intro p hp
    change ENNReal.ofReal (p.1^3/hemiRoot p.2)=ENNReal.ofReal (p.1^3)*ENNReal.ofReal (1/hemiRoot p.2)
    rw [div_eq_mul_inv,one_div,ENNReal.ofReal_mul (pow_nonneg hp.1.1.le _)]
  rw [he]
  change (∫⁻ p, ENNReal.ofReal (p.1^3)*ENNReal.ofReal (1/hemiRoot p.2) ∂
    ((volume : Measure ℝ).prod (volume : Measure P3)).restrict (Ioo (0:ℝ) 1 ×ˢ (B∩bBall)))=_
  rw [←Measure.prod_restrict]
  let f : ℝ→ℝ≥0∞ := fun r=>ENNReal.ofReal (r^3)
  let g : P3→ℝ≥0∞ := fun b=>ENNReal.ofReal (1/hemiRoot b)
  have hf : Measurable f := (measurable_id.pow_const 3).ennreal_ofReal
  have hg : Measurable g := (measurable_const.div (Real.continuous_sqrt.comp
      (continuous_const.sub bSq_continuous)).measurable).ennreal_ofReal
  change (∫⁻ p, f p.1*g p.2 ∂((volume : Measure ℝ).restrict (Ioo 0 1)).prod
      ((volume : Measure P3).restrict (B∩bBall)))=_
  rw [lintegral_prod_mul (f:=f) (g:=g) hf.aemeasurable hg.aemeasurable]
  unfold f g
  rw [radial_cone_integral]

/-- Genuine unnormalized S³ surface measure on the positive
hemisphere, expressed in the three physical vector coordinates. -/
theorem sphere_hemisphere_density (B : Set P3) (hB : MeasurableSet B) :
    sphereHaar (hemiSet B)=∫⁻ b in B∩bBall,ENNReal.ofReal (1/hemiRoot b) := by
  rw [hemisphere_measure_lintegral B hB,cone_lintegral_split B,cone_lintegral_factored B hB,←mul_assoc]
  have he : (4:ℝ≥0∞)*ENNReal.ofReal (1/4)=1 := by
    rw [show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  rw [he,one_mul]

/-- The actual NORMALIZED S³ measure carries the true hemisphere
density with exactly 1/(2π²), not an arbitrary angular normalization. -/
theorem normalized_hemisphere_density (B : Set P3) (hB : MeasurableSet B) :
    normalizedSphereHaar (hemiSet B) =
      ENNReal.ofReal (1/(2*Real.pi^2)) *
        (∫⁻ b in B∩bBall,ENNReal.ofReal (1/hemiRoot b)) := by
  rw [normalizedSphereHaar,Measure.smul_apply,smul_eq_mul,sphereHaar_mass,
    sphere_hemisphere_density B hB,one_div,ENNReal.ofReal_inv_of_pos (by positivity)]

def physicalVectorPart (g : B1PaperLite.SU2) : P3 := tail3 (qCoord g.val).ofLp
def positiveHemisphere : Set B1PaperLite.SU2 := {g | 0<(qCoord g.val) 0}

theorem physicalVectorPart_measurable : Measurable physicalVectorPart :=
  (tail3_continuous.comp ((PiLp.continuous_ofLp 2 _).comp
    (qCoord_continuous.comp continuous_subtype_val))).measurable

theorem positiveHemisphere_measurable : MeasurableSet positiveHemisphere :=
  measurableSet_lt measurable_const
    ((PiLp.continuous_apply 2 _ 0).comp (qCoord_continuous.comp continuous_subtype_val)).measurable

/-- Genuine actual single-link Haar equality in positive-hemisphere
coordinates, with exact Lebesgue density 1/(2π² sqrt(1-|b|²)).
No assumption about the desired eventual exponential Jacobian. -/
theorem actual_SU2_hemisphere_density :
    Measure.map physicalVectorPart (B1PaperLite.haar.restrict positiveHemisphere) =
      (volume.restrict bBall).withDensity (fun b : P3=>
        ENNReal.ofReal (1/(2*Real.pi^2*hemiRoot b))) := by
  ext B hB
  rw [Measure.map_apply physicalVectorPart_measurable hB,
    Measure.restrict_apply (physicalVectorPart_measurable hB)]
  have he : physicalVectorPart ⁻¹' B∩positiveHemisphere=su2ToSphere ⁻¹' hemiSet B := by
    ext g
    simp [physicalVectorPart,positiveHemisphere,hemiSet,su2ToSphere,and_comm]
  rw [he,←Measure.map_apply su2ToSphere_continuous.measurable (hemiSet_measurable hB),
    actual_SU2_haar_toSphere,normalized_hemisphere_density B hB,withDensity_apply _ hB]
  rw [Measure.restrict_restrict hB]
  rw [←lintegral_const_mul]
  apply setLIntegral_congr_fun (hB.inter (measurableSet_lt bSq_continuous.measurable measurable_const))
  intro b _
  change ENNReal.ofReal (1/(2*Real.pi^2))*ENNReal.ofReal (1/hemiRoot b)=ENNReal.ofReal (1/(2*Real.pi^2*hemiRoot b))
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/(2*Real.pi^2))]
  congr 1
  ring
  · exact (measurable_const.div (Real.continuous_sqrt.comp
      (continuous_const.sub bSq_continuous)).measurable).ennreal_ofReal

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actual_SU2_hemisphere_density
