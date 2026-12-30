import SpectralPower
import SpectralProfiles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral

/-! Exact identification of bounded spectral resolvent and heat
flow of the SAME unbounded generator. The vector average is preserved;
CFC integration is on Ioc (0,1], avoiding the discontinuous
joint scalar exponent at (0,0). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra Interval
open Filter Set MeasureTheory Paper.CanonicalOS Step19Prep.Generator
namespace Step19Prep.Spectral
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

def weightedScalar (t r : ℝ) : ℝ := Real.exp (-t)*r^t

theorem weightedScalar_continuousOn :
    ContinuousOn (Function.uncurry weightedScalar)
      (Ioc (0:ℝ) 1 ×ˢ spectrum ℝ (F.E 1)) := by
  intro x hx
  have hp : 0<x.1 := hx.1.1
  have hs : ContinuousAt (fun z : ℝ×ℝ=>z.2^z.1) x := by
    exact (Real.continuousAt_rpow_of_pos (x.2,x.1) hp).comp_of_eq continuous_swap.continuousAt rfl
  exact ((Real.continuous_exp.continuousAt.comp continuous_fst.continuousAt.neg).mul hs).continuousWithinAt

theorem weightedScalar_bound {t r : ℝ} (ht : t∈Ioc 0 1)
    (hr : r∈spectrum ℝ (F.E 1)) : ‖weightedScalar t r‖≤1 := by
  have hr' := time_spectrum F 1 hr
  have hp : 0≤r^t := Real.rpow_nonneg hr'.1 _
  rw [weightedScalar,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg hp]
  exact mul_le_one₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)) hp
    (Real.rpow_le_one hr'.1 hr'.2 ht.1.le)

theorem weightedScalar_cfc (t : ℝ) (ht : 0<t) :
    cfc (weightedScalar t) (F.E 1)=Real.exp (-t) • F.E t.toNNReal := by
  change cfc (fun r:ℝ=>Real.exp (-t)*r^t) (F.E 1)=_
  rw [cfc_const_mul _ _ _ (Real.continuous_rpow_const ht.le).continuousOn]
  rw [time_cfc F t.toNNReal,Real.coe_toNNReal _ ht.le]

theorem weighted_operator_integrable :
    IntegrableOn (fun t : ℝ => cfc (weightedScalar t) (F.E 1)) (Ioc 0 1) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  exact integrableOn_cfc measurableSet_Ioc weightedScalar (fun _=>1) (F.E 1)
    (weightedScalar_continuousOn F)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht _ hr=>weightedScalar_bound F ht hr)
    (hasFiniteIntegral_const 1) (time_nonneg F 1).isSelfAdjoint

theorem average_cfc_integral :
    average F = cfc (fun r=>∫ t in Ioc (0:ℝ) 1,weightedScalar t r) (F.E 1) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  rw [cfc_setIntegral measurableSet_Ioc weightedScalar (fun _=>1) (F.E 1)
    (weightedScalar_continuousOn F)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht _ hr=>weightedScalar_bound F ht hr)
    (hasFiniteIntegral_const 1) (time_nonneg F 1).isSelfAdjoint]
  ext x
  rw [average_apply,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have h := ((ContinuousLinearMap.apply ℂ S.H x).integral_comp_comm
    (weighted_operator_integrable F)).symm
  change (∫ t in Ioc (0:ℝ) 1,cfc (weightedScalar t) (F.E 1)) x =
    ∫ t in Ioc (0:ℝ) 1,cfc (weightedScalar t) (F.E 1) x at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change weightedOrbit F x t = (cfc (weightedScalar t) (F.E 1)) x
  rw [weightedScalar_cfc F t ht.1]
  rfl

theorem edge_cfc : edge F=cfc edgeProfile (F.E 1) := by
  change edge F=cfc (fun r:ℝ=>1-Real.exp (-1)*r) (F.E 1)
  rw [cfc_sub (fun _ : ℝ=>1) (fun r:ℝ=>Real.exp (-1)*r) (F.E 1)
    continuousOn_const (continuousOn_const.mul continuousOn_id),
    cfc_const_one ℝ (F.E 1) (time_nonneg F 1).isSelfAdjoint,
    cfc_const_mul_id _ _ (time_nonneg F 1).isSelfAdjoint]
  rfl

/-- The scalar-resolvent profile is evaluated on the actual E(1). -/
def resolvent : S.H→L[ℂ] S.H := cfc resolventProfile (F.E 1)

theorem resolvent_mul_edge : resolvent F * edge F=average F := by
  rw [average_cfc_integral,edge_cfc,resolvent,←cfc_mul resolventProfile edgeProfile (F.E 1)
    (resolventProfile_continuous.mono (time_spectrum F 1))
    (by unfold edgeProfile; fun_prop)]
  exact cfc_congr fun r hr=>(scalar_average (time_spectrum F 1 hr)).symm

/-- Exact domain graph: R y belongs to the already-constructed H domain,
and (H+I)Ry=y. No independent diagonal Hilbert space is substituted. -/
theorem resolvent_right_inverse (y : S.H) :
    ∃ x : (generator F).domain,(x:S.H)=resolvent F y ∧ generator F x+(x:S.H)=y := by
  obtain ⟨z,hz⟩ := edge_surjective F y
  have he : resolvent F y=average F z := by
    rw [←hz,←mul_apply_eq_comp,resolvent_mul_edge]
  refine ⟨domainEquiv F z,?_,?_⟩
  · rw [domainEquiv_apply,he]
  · rw [generator_apply_average,domainEquiv_apply,sub_add_cancel,hz]

theorem resolvent_left_inverse (x : (generator F).domain) :
    resolvent F (generator F x+(x:S.H))=x := by
  obtain ⟨z,rfl⟩ := (domainEquiv F).surjective x
  rw [generator_apply_average,domainEquiv_apply,sub_add_cancel,←mul_apply_eq_comp,
    resolvent_mul_edge]

theorem resolvent_range : LinearMap.range (resolvent F).toLinearMap=(generator F).domain := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨v,hv,_⟩ := resolvent_right_inverse F y
    change resolvent F y ∈ (generator F).domain
    rw [←hv]
    exact v.property
  · intro hx
    exact ⟨generator F ⟨x,hx⟩+x,resolvent_left_inverse F ⟨x,hx⟩⟩

theorem resolvent_injective : Function.Injective (resolvent F) := by
  intro y z hyz
  obtain ⟨x,hx,hy⟩ := resolvent_right_inverse F y
  obtain ⟨w,hw,hz⟩ := resolvent_right_inverse F z
  have h : x=w := Subtype.ext (hx.trans (hyz.trans hw.symm))
  rw [h,hz] at hy
  exact hy.symm

theorem resolvent_dense : DenseRange (resolvent F) := by
  change Dense (LinearMap.range (resolvent F).toLinearMap : Set S.H)
  rw [resolvent_range]
  exact domain_dense F

theorem resolvent_spectrum : spectrum ℝ (resolvent F) ⊆ Icc 0 1 := by
  rw [resolvent,cfc_map_spectrum _ _ (time_nonneg F 1).isSelfAdjoint
    (resolventProfile_continuous.mono (time_spectrum F 1))]
  rintro _ ⟨r,hr,rfl⟩
  exact resolventProfile_mem (time_spectrum F 1 hr)

/-- E(t) is the bounded continuous functional calculus of the exact
resolvent R=(I+H)^(-1), not merely a semigroup with the same formal
differential equation. For t>0, the profile vanishes at the possible
spectral point R=0. -/
theorem heat_resolvent (t : ℝ≥0) (ht : 0<t) :
    F.E t=cfc (heatProfile (t:ℝ)) (resolvent F) := by
  have ht' : (0:ℝ)<(t:ℝ) := by exact_mod_cast ht
  have hs : resolventProfile '' spectrum ℝ (F.E 1) ⊆ Icc 0 1 := by
    rintro _ ⟨r,hr,rfl⟩
    exact resolventProfile_mem (time_spectrum F 1 hr)
  have hc := (heatProfile_continuous ht').mono hs
  rw [time_cfc,resolvent,←cfc_comp _ _ _ (time_nonneg F 1).isSelfAdjoint hc
    (resolventProfile_continuous.mono (time_spectrum F 1))]
  exact cfc_congr fun r hr=>(heat_resolventProfile ht' (time_spectrum F 1 hr)).symm

end Step19Prep.Spectral
