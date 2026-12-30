import WeightedPhase

/-! Actual unitary time group on the same OS Hilbert via density of ran R.
No Borel functional calculus or presumed Stone group. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal CStarAlgebra InnerProductSpace
open Filter Set Paper.CanonicalOS Step19Prep.Generator
namespace Step19Prep.Spectral
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

def realTime (t : ℝ) : S.H→L[ℂ] S.H :=
  (phaseOp F t).toLinearMap.extendOfNorm (resolvent F).toLinearMap

theorem realTime_on_range (t : ℝ) (x : S.H) :
    realTime F t (resolvent F x)=phaseOp F t x :=
  LinearMap.extendOfNorm_eq (resolvent_dense F) ⟨1,fun y=>by
    change ‖phaseOp F t y‖≤1*‖resolvent F y‖
    rw [phaseOp_norm,one_mul]⟩ x

theorem realTime_isometry (t : ℝ) (x : S.H) : ‖realTime F t x‖=‖x‖ := by
  refine (resolvent_dense F).induction_on (p:=fun x:S.H=>‖realTime F t x‖=‖x‖) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro z
  rw [realTime_on_range,phaseOp_norm]

theorem realTime_zero : realTime F 0=1 := by
  ext x
  refine (resolvent_dense F).induction_on (p:=fun x:S.H=>realTime F 0 x=(1:S.H→L[ℂ] S.H) x) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro z
  rw [realTime_on_range,phaseOp_zero]
  rfl

theorem resolvent_square_dense : DenseRange (fun x : S.H => resolvent F (resolvent F x)) :=
  (resolvent_dense F).comp (resolvent_dense F) (resolvent F).continuous

theorem realTime_add (s t : ℝ) : realTime F (s+t)=realTime F s*realTime F t := by
  ext x
  change realTime F (s+t) x=realTime F s (realTime F t x)
  refine (resolvent_square_dense F).induction_on (p:=fun x:S.H=>realTime F (s+t) x=realTime F s (realTime F t x)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro z
  rw [realTime_on_range,realTime_on_range F t]
  have hc : phaseOp F t (resolvent F z)=resolvent F (phaseOp F t z) :=
    congrArg (fun A : S.H→L[ℂ] S.H=>A z) (phaseOp_comm F t).eq
  have hcs : phaseOp F (s+t) (resolvent F z)=resolvent F (phaseOp F (s+t) z) :=
    congrArg (fun A : S.H→L[ℂ] S.H=>A z) (phaseOp_comm F (s+t)).eq
  rw [hc,realTime_on_range,hcs,←mul_apply_eq_comp,←mul_apply_eq_comp,phaseOp_mul]

theorem realTime_inverse (t : ℝ) :
    realTime F (-t)*realTime F t=1 ∧ realTime F t*realTime F (-t)=1 := by
  rw [←realTime_add,←realTime_add,neg_add_cancel,add_neg_cancel,realTime_zero]
  exact ⟨rfl,rfl⟩

theorem realTime_star (t : ℝ) : star (realTime F t)=realTime F (-t) := by
  have h : star (realTime F t)*realTime F t=1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (realTime_isometry F t)
  calc
    _ = star (realTime F t)*1 := (mul_one _).symm
    _ = star (realTime F t)*(realTime F t*realTime F (-t)) := by rw [(realTime_inverse F t).2]
    _ = _ := by rw [←mul_assoc,h,one_mul]

theorem realTime_unitary (t : ℝ) : realTime F t∈unitary (S.H→L[ℂ] S.H) := by
  rw [Unitary.mem_iff]
  rw [realTime_star]
  exact realTime_inverse F t

/-- The continuous range-weighted phase family is norm-continuous on
the compact real spectrum (as a complex-valued continuous function). -/
def phaseProfile (t : ℝ) : C(spectrum ℂ (resolvent F),ℂ) :=
  ⟨fun z=>phase t z,(phase_continuousOn F t).restrict⟩

theorem phaseProfile_continuous : Continuous (phaseProfile F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  intro p
  change ContinuousAt (fun x : ℝ×spectrum ℂ (resolvent F)=>phase x.1 x.2) p
  by_cases hz : (p.2:ℂ)=0
  · rw [ContinuousAt,hz,phase_zero,tendsto_zero_iff_norm_tendsto_zero]
    simp only [phase_norm]
    have h := (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).continuousAt (x:=p)
    simpa [ContinuousAt,Function.comp_def,hz] using h
  · have hp : (p.2:ℂ).re≠0 := by
      intro h
      apply hz
      rw [(resolvent_complex_spectrum F _ p.2.property).2,h,Complex.ofReal_zero]
    have hc : ContinuousAt (fun x : ℝ×spectrum ℂ (resolvent F)=>(x.2:ℂ).re⁻¹-1) p :=
      ((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.inv₀ hp).sub continuousAt_const
    have hcd : ContinuousAt (fun x : ℝ×spectrum ℂ (resolvent F)=>
      (((x.1*((x.2:ℂ).re⁻¹-1):ℝ):ℂ)*Complex.I)) p :=
      (Complex.continuous_ofReal.continuousAt.comp (continuous_fst.continuousAt.mul hc)).mul continuousAt_const
    exact ((continuous_subtype_val.comp continuous_snd).continuousAt.mul
      (Complex.continuous_exp.continuousAt.comp hcd))

theorem phaseOp_continuous : Continuous (phaseOp F) := by
  have h : phaseOp F=fun t=>cfcL (R:=ℂ) (resolvent_selfAdjoint F).isStarNormal (phaseProfile F t) := by
    funext t
    exact cfc_apply _ _ (resolvent_selfAdjoint F).isStarNormal (phase_continuousOn F t)
  rw [h]
  exact (cfcL _).continuous.comp (phaseProfile_continuous F)

theorem realTime_strong (x : S.H) : Continuous (fun t=>realTime F t x) := by
  have hl (t : ℝ) (u v : S.H) : dist (realTime F t u) (realTime F t v)=dist u v := by
    simp only [dist_eq_norm,←map_sub,realTime_isometry]
  apply continuous_iff_continuousAt.2
  intro t
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨u,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.1 (resolvent_dense F x) (ε/3) (by positivity)
  have hc := (ContinuousLinearMap.apply ℂ S.H y).continuous.comp (phaseOp_continuous F)
  have hn := Metric.tendsto_nhds.1 (hc.continuousAt (x:=t)).tendsto (ε/3) (by positivity)
  filter_upwards [hn] with s hs
  have hleft := hl s x (resolvent F y)
  have hright := hl t (resolvent F y) x
  have htri := dist_triangle (realTime F s x) (realTime F s (resolvent F y)) (realTime F t x)
  have htri' := dist_triangle (realTime F s (resolvent F y)) (realTime F t (resolvent F y)) (realTime F t x)
  simp only [realTime_on_range,Function.comp_apply,ContinuousLinearMap.apply_apply] at htri htri' hleft hright hs
  rw [dist_comm (resolvent F y) x] at hright
  linarith


theorem realTime_resolvent_comm (t : ℝ) : Commute (realTime F t) (resolvent F) := by
  change realTime F t * resolvent F = resolvent F * realTime F t
  ext x
  change realTime F t (resolvent F x)=resolvent F (realTime F t x)
  refine (resolvent_dense F).induction_on (p:=fun x:S.H=>realTime F t (resolvent F x)=resolvent F (realTime F t x)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [realTime_on_range,realTime_on_range]
  exact congrArg (fun A : S.H→L[ℂ] S.H=>A y) (phaseOp_comm F t).eq

theorem resolvent_space_comm (v : V) : Commute (resolvent F) (F.U v) := by
  change resolvent F*F.U v=F.U v*resolvent F
  ext y
  obtain ⟨x,hx,hy⟩ := resolvent_right_inverse F y
  obtain ⟨z,hz,hHz⟩ := generator_space_domain F v x
  have hzy : generator F z+(z:S.H)=F.U v y := by
    rw [hz,hHz,←map_add,hy]
  change resolvent F (F.U v y)=F.U v (resolvent F y)
  rw [←hzy,resolvent_left_inverse,hz,hx]

theorem realTime_space_comm (t : ℝ) (v : V) :
    Commute (realTime F t) (F.U v) := by
  change realTime F t*F.U v=F.U v*realTime F t
  ext x
  change realTime F t (F.U v x)=F.U v (realTime F t x)
  refine (resolvent_dense F).induction_on (p:=fun x:S.H=>realTime F t (F.U v x)=F.U v (realTime F t x)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  have h := congrArg (fun A : S.H→L[ℂ] S.H=>A y) (resolvent_space_comm F v).eq
  change realTime F t (F.U v (resolvent F y))= F.U v (realTime F t (resolvent F y))
  change resolvent F (F.U v y)=F.U v (resolvent F y) at h
  rw [←h,realTime_on_range,realTime_on_range]
  exact congrArg (fun A : S.H→L[ℂ] S.H=>A y)
    ((resolvent_selfAdjoint F).commute_cfc (resolvent_space_comm F v) (phase t)).eq

theorem realTime_time_comm (s : ℝ) (t : ℝ≥0) :
    Commute (realTime F s) (F.E t) := by
  rcases eq_or_lt_of_le (by positivity : 0≤t) with h|h
  · rw [←h,F.time_zero]
    exact Commute.one_right _
  · rw [heat_resolvent F t h]
    exact ((realTime_resolvent_comm F s).symm.cfc_real _).symm

end Step19Prep.Spectral
