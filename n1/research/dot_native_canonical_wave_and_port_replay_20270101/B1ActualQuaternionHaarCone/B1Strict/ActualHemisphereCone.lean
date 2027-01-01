import ActualQuaternionConeJacobian

/-! Exact image of the true positive-hemisphere radial cone under the
volume-preserving Euclidean/Pi coordinate equivalence. Includes the
pole b=0, never replaces it by an arbitrary angular chart. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
open Classical Matrix Real MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology Pointwise

def bBall : Set P3 := {b | bSq b<1}

def hemiSet (B : Set P3) : Set S3 :=
  {q | 0<q.val 0 ∧ tail3 q.val.ofLp∈B}

def coneDomain (B : Set P3) : Set P4 :=
  {x | x 0∈Ioo (0:ℝ) 1 ∧ tail3 x∈B ∧ tailSq x<1}

theorem tail3_continuous : Continuous tail3 :=
  continuous_pi fun j=>continuous_apply j.succ

theorem bSq_continuous : Continuous bSq := by unfold bSq; fun_prop

theorem hemiSet_measurable {B : Set P3} (hB : MeasurableSet B) :
    MeasurableSet (hemiSet B) := by
  unfold hemiSet
  exact (measurableSet_lt measurable_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable).inter
      ((tail3_continuous.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).measurable hB)

theorem coneDomain_measurable {B : Set P3} (hB : MeasurableSet B) :
    MeasurableSet (coneDomain B) := by
  unfold coneDomain
  exact ((measurable_pi_apply 0) measurableSet_Ioo).inter
    ((tail3_continuous.measurable hB).inter
      (measurableSet_lt (bSq_continuous.comp tail3_continuous).measurable measurable_const))

theorem hemi_tailSq_lt (q : S3) (hq : 0<q.val 0) : bSq (tail3 q.val.ofLp)<1 := by
  have hn : ‖q.val‖=1 := mem_sphere_zero_iff_norm.mp q.property
  have hs := e4_norm_sq q.val
  rw [hn] at hs
  unfold bSq tail3
  change q.val 1^2+q.val 2^2+q.val 3^2<1
  nlinarith [sq_pos_of_pos hq]

theorem hemi_root_eq (q : S3) (hq : 0<q.val 0) :
    hemiRoot (tail3 q.val.ofLp)=q.val 0 := by
  have hn : ‖q.val‖=1 := mem_sphere_zero_iff_norm.mp q.property
  have hs := e4_norm_sq q.val
  rw [hn] at hs
  have he : 1-bSq (tail3 q.val.ofLp)=q.val 0^2 := by
    unfold bSq tail3
    change 1-(q.val 1^2+q.val 2^2+q.val 3^2)=_
    nlinarith
  unfold hemiRoot
  rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hq]

def sq4 (x : P4) : ℝ := x 0^2+x 1^2+x 2^2+x 3^2

theorem coneMap_sq (x : P4) (h : tailSq x<1) : sq4 (coneMap x)=x 0^2 := by
  change (x 0*coneRoot x)^2+(x 0*x 1)^2+(x 0*x 2)^2+(x 0*x 3)^2=x 0^2
  rw [mul_pow,coneRoot_sq x h]
  unfold tailSq bSq tail3
  change x 0^2*(1-(x 1^2+x 2^2+x 3^2))+(x 0*x 1)^2+(x 0*x 2)^2+(x 0*x 3)^2=_
  ring

theorem coneMap_injOn (B : Set P3) : Set.InjOn coneMap (coneDomain B) := by
  intro x hx y hy he
  have hr := congrArg sq4 he
  rw [coneMap_sq x hx.2.2,coneMap_sq y hy.2.2] at hr
  have h0 : x 0=y 0 := (sq_eq_sq₀ hx.1.1.le hy.1.1.le).mp hr
  funext i
  refine Fin.cases h0 (fun j=> ?_) i
  have hj := congrFun he j.succ
  change x 0*x j.succ=y 0*y j.succ at hj
  rw [←h0] at hj
  exact mul_left_cancel₀ hx.1.1.ne' hj

theorem coneDomain_image (B : Set P3) :
    coneMap '' coneDomain B =
      WithLp.ofLp '' (Ioo (0:ℝ) 1 • ((↑) '' hemiSet B : Set E4)) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    let z : E4 := WithLp.toLp 2 (Fin.cons (coneRoot x) (tail3 x))
    have hz2 : ‖z‖^2=1 := by
      rw [e4_norm_sq]
      change coneRoot x^2+x 1^2+x 2^2+x 3^2=1
      rw [coneRoot_sq x hx.2.2]
      unfold tailSq bSq tail3
      change 1-(x 1^2+x 2^2+x 3^2)+x 1^2+x 2^2+x 3^2=1
      ring
    have hz : ‖z‖=1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz2)
    let q : S3 := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
    have hq : q∈hemiSet B := by
      refine ⟨coneRoot_pos x hx.2.2,?_⟩
      change tail3 x∈B
      exact hx.2.1
    refine ⟨x 0 • z,mem_smul.mpr ⟨x 0,hx.1,z,⟨q,hq,rfl⟩,rfl⟩,?_⟩
    funext i
    refine Fin.cases ?_ (fun j=> ?_) i <;> rfl
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨r,hr,u,⟨q,hq,rfl⟩,he⟩ := mem_smul.mp hy
    let x : P4 := Fin.cons r (tail3 q.val.ofLp)
    have hx : x∈coneDomain B := by
      refine ⟨hr, hq.2,?_⟩
      change bSq (tail3 q.val.ofLp)<1
      exact hemi_tailSq_lt q hq.1
    refine ⟨x,hx,?_⟩
    rw [←he]
    have hroot : coneRoot x=q.val 0 := hemi_root_eq q hq.1
    funext i
    refine Fin.cases ?_ (fun j=> ?_) i
    · change r*coneRoot x=r*q.val 0
      rw [hroot]
    · rfl

/-- The actual unnormalized surface measure equals four times volume of
this cone image; now the volume is in precisely the Pi4 coordinates
where the genuine Frechet determinant was computed. -/
theorem hemisphere_measure_cone (B : Set P3) (hB : MeasurableSet B) :
    sphereHaar (hemiSet B)=4*(volume : Measure P4) (coneMap '' coneDomain B) := by
  unfold sphereHaar
  rw [Measure.toSphere_apply' _ (hemiSet_measurable hB),show Module.finrank ℝ E4=4 by simp]
  rw [coneDomain_image]
  let e := (MeasurableEquiv.toLp 2 P4).symm
  have hp : MeasurePreserving e (volume : Measure E4) (volume : Measure P4) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  let C : Set E4 := Ioo (0:ℝ) 1 • ((↑) '' hemiSet B)
  change (4:ℝ≥0∞)*(volume : Measure E4) C =
    4*(volume : Measure P4) (e '' C)
  have he := e.measurableEmbedding.map_apply (volume : Measure E4) (e '' C)
  rw [hp.map_eq,Set.preimage_image_eq _ e.injective] at he
  rw [he]

/-- Apply the actual volume Jacobian theorem, with verified injectivity,
open-cone derivative, and measurable physical domain. -/
theorem hemisphere_measure_lintegral (B : Set P3) (hB : MeasurableSet B) :
    sphereHaar (hemiSet B)=
      4*∫⁻ x in coneDomain B,ENNReal.ofReal ((x 0)^3/coneRoot x) := by
  rw [hemisphere_measure_cone B hB]
  have hj := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ:=(volume : Measure P4)) (f:=coneMap) (f':=coneDeriv)
    (coneDomain_measurable hB)
    (fun x hx=>(coneMap_hasFDeriv x hx.2.2).hasFDerivWithinAt)
    (coneMap_injOn B) (fun _=>1)
  simp only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] at hj
  rw [hj]
  congr 1
  apply setLIntegral_congr_fun (coneDomain_measurable hB)
  intro x hx
  change ENNReal.ofReal |(coneDeriv x).det|=ENNReal.ofReal (x 0^3/coneRoot x)
  rw [coneDeriv_det x hx.2.2,abs_of_nonneg (div_nonneg (pow_nonneg hx.1.1.le _) (coneRoot_pos x hx.2.2).le)]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.hemisphere_measure_lintegral
