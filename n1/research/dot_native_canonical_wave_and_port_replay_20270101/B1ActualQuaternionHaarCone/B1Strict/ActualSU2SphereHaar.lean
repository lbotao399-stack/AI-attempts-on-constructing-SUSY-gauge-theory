import ActualQuaternionSphere
import PaperStep12SphereInvariance

/-! Exact identification of owner's normalized SU(2) Haar with
normalized actual Euclidean S^3 cone/surface measure in the physical
Pauli coordinate convention. Uses #2123 genuine rotation invariance
and actual Haar uniqueness, not a postulated spherical density. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
open Classical Matrix Complex MeasureTheory Set Metric
open scoped BigOperators Matrix.Norms.L2Operator Real ENNReal Pointwise
attribute [local instance] YM.CF.opCStarAlgebra

abbrev S3 := sphere (0:E4) 1

def su2ToSphere (g : B1PaperLite.SU2) : S3 :=
  ⟨qCoord g.val,mem_sphere_zero_iff_norm.mpr (qCoord_norm g)⟩

def sphereToSU2 (x : S3) : B1PaperLite.SU2 :=
  ⟨qMatrix x.val,Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
        rw [qMatrix_mul_star]
        have hn := mem_sphere_zero_iff_norm.mp x.property
        simp [hn]),
      by rw [qMatrix_det]; simp [mem_sphere_zero_iff_norm.mp x.property]⟩⟩

theorem sphereToSU2_su2ToSphere (g : B1PaperLite.SU2) : sphereToSU2 (su2ToSphere g)=g :=
  Subtype.ext (qMatrix_qCoord g)

theorem su2ToSphere_sphereToSU2 (x : S3) : su2ToSphere (sphereToSU2 x)=x :=
  Subtype.ext (qCoord_qMatrix x.val)

theorem qCoord_continuous : Continuous qCoord := by
  unfold qCoord
  refine (PiLp.continuous_toLp 2 _).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem qMatrix_continuous : Continuous qMatrix := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [qMatrix] <;> fun_prop

theorem su2ToSphere_continuous : Continuous su2ToSphere :=
  (qCoord_continuous.comp continuous_subtype_val).subtype_mk _

theorem sphereToSU2_continuous : Continuous sphereToSU2 :=
  (qMatrix_continuous.comp continuous_subtype_val).subtype_mk _

def su2SphereEquiv : B1PaperLite.SU2 ≃ᵐ S3 where
  toEquiv := ⟨su2ToSphere,sphereToSU2,sphereToSU2_su2ToSphere,su2ToSphere_sphereToSU2⟩
  measurable_toFun := su2ToSphere_continuous.measurable
  measurable_invFun := sphereToSU2_continuous.measurable

/-- The original actual left multiplication on SU(2) intertwines the
explicit linear orthogonal rotation in ambient R4. -/
theorem sphere_left_transport (g : B1PaperLite.SU2) (x : S3) :
    sphereToSU2 (Paper.Step12SphereInvariance.sphereMap (qLeftIso g) x)=
      g*sphereToSU2 x := Subtype.ext (qLeft_mat g x.val)

def sphereHaar : Measure S3 := (volume : Measure E4).toSphere

instance : IsFiniteMeasure sphereHaar := by unfold sphereHaar; infer_instance

theorem sphereHaar_mass : sphereHaar univ=ENNReal.ofReal (2*Real.pi^2) := by
  have h := Paper.Step12SphereMeasure.actual_area
  change sphereHaar.real univ=2*Real.pi^2 at h
  rw [←ENNReal.ofReal_toReal (measure_ne_top sphereHaar _)]
  rw [←measureReal_def,h]

def normalizedSphereHaar : Measure S3 := (sphereHaar univ)⁻¹ • sphereHaar

instance : IsProbabilityMeasure normalizedSphereHaar := ⟨by
  unfold normalizedSphereHaar
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by rw [sphereHaar_mass]; positivity) (measure_ne_top sphereHaar _)⟩

theorem normalizedSphereHaar_rotation (Q : E4≃ₗᵢ[ℝ] E4) :
    Measure.map (Paper.Step12SphereInvariance.sphereMap Q) normalizedSphereHaar=
      normalizedSphereHaar := by
  have hQ := Paper.Step12SphereInvariance.actual_sphere_rotation Q
  ext s hs
  rw [Measure.map_apply hQ.measurable hs,normalizedSphereHaar,Measure.smul_apply,Measure.smul_apply]
  have he : sphereHaar (Paper.Step12SphereInvariance.sphereMap Q ⁻¹' s)=sphereHaar s := by
    rw [←Measure.map_apply hQ.measurable hs]
    exact congrArg (fun m : Measure S3=>m s) hQ.map_eq
  rw [he]

def transportedSphereHaar : Measure B1PaperLite.SU2 :=
  Measure.map sphereToSU2 normalizedSphereHaar

instance : IsProbabilityMeasure transportedSphereHaar :=
  Measure.isProbabilityMeasure_map sphereToSU2_continuous.measurable.aemeasurable

instance : Measure.IsMulLeftInvariant transportedSphereHaar where
  map_mul_left_eq_self g := by
    unfold transportedSphereHaar
    have hm : Measurable (fun u : B1PaperLite.SU2=>g*u) := measurable_const.mul measurable_id
    rw [Measure.map_map hm sphereToSU2_continuous.measurable]
    have he : (fun u : S3=>g*sphereToSU2 u)=
      sphereToSU2 ∘ Paper.Step12SphereInvariance.sphereMap (qLeftIso g) :=
      funext (fun u=>(sphere_left_transport g u).symm)
    change Measure.map (fun u : S3=>g*sphereToSU2 u) normalizedSphereHaar=_
    rw [he,←Measure.map_map sphereToSU2_continuous.measurable
      (Paper.Step12SphereInvariance.sphereMap_continuous (qLeftIso g)).measurable,
      normalizedSphereHaar_rotation]

/-- Genuine normalized spherical Haar identification, all SU2 elements
including the two poles and arbitrary group translations. -/
theorem actual_sphere_toSU2_haar : transportedSphereHaar=B1PaperLite.haar := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace transportedSphereHaar B1PaperLite.haar
  have hm := congrArg (fun μ : Measure B1PaperLite.SU2=>μ univ) h
  simp only [measure_univ,Measure.smul_apply,ENNReal.smul_one] at hm
  have hfac : transportedSphereHaar.haarScalarFactor B1PaperLite.haar=1 := by exact_mod_cast hm.symm
  rw [h,hfac,one_smul]

theorem actual_SU2_haar_toSphere :
    Measure.map su2ToSphere B1PaperLite.haar=normalizedSphereHaar := by
  rw [←actual_sphere_toSU2_haar]
  unfold transportedSphereHaar
  rw [Measure.map_map su2ToSphere_continuous.measurable sphereToSU2_continuous.measurable]
  have he : su2ToSphere ∘ sphereToSU2=id := funext su2ToSphere_sphereToSU2
  rw [he,Measure.map_id]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actual_SU2_haar_toSphere
