import RealTimeDomain
import ActualWordFlow

/-! Literal Paper.Space translations in Target's time-index-3 convention.
The normal group is exactly the previous same-H real-time group and the
spatial group is exactly the canonical jointly smeared half-word action.
No Lorentz or spectral cone is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra
open Filter Set Step18.Canonical Step19Prep.Actual Paper.CanonicalOS
namespace Step19Prep.Spacetime
open Step19Prep.Spectral Step19Prep.Generator

abbrev spacePart := transverse (3:Fin 4)

def timeAxis (t : ℝ) : Paper.Space := EuclideanSpace.single 3 t

@[simp] theorem timeAxis_at_time (t : ℝ) : timeAxis t 3=t := by simp [timeAxis]

def spatialPart (a : Paper.Space) : spacePart :=
  ⟨a-timeAxis (a 3),by change (a-timeAxis (a 3)) 3=0; simp⟩

theorem spatialPart_continuous : Continuous spatialPart := by
  apply Continuous.subtype_mk
  change Continuous (fun a : Paper.Space=>a-timeAxis (a 3))
  have he (t : ℝ) : timeAxis t=t • (EuclideanSpace.single 3 1 : Paper.Space) := by
    ext i
    by_cases hi : i=(3:Fin 4) <;> simp [timeAxis,hi]
  simp_rw [he]
  fun_prop

@[simp] theorem spatialPart_add (a b : Paper.Space) :
    spatialPart (a+b)=spatialPart a+spatialPart b := by
  apply Subtype.ext
  ext i
  change (a+b-timeAxis ((a+b) 3)) i=(a-timeAxis (a 3)+(b-timeAxis (b 3))) i
  by_cases h : i=(3:Fin 4) <;> simp [timeAxis,h]

@[simp] theorem spatialPart_zero : spatialPart 0=0 := by
  apply Subtype.ext
  ext i
  simp [spatialPart,timeAxis]

@[simp] theorem spatialPart_timeAxis (t : ℝ) : spatialPart (timeAxis t)=0 := by
  apply Subtype.ext
  change timeAxis t-timeAxis (timeAxis t 3)=0
  rw [timeAxis_at_time,sub_self]

@[simp] theorem spatialPart_tangent (v : spacePart) : spatialPart (v:Paper.Space)=v := by
  apply Subtype.ext
  change (v:Paper.Space)-timeAxis ((v:Paper.Space) 3)=v
  have hv : (v:Paper.Space) 3=0 := v.property
  rw [hv]
  simp [timeAxis]

theorem physical_split (a : Paper.Space) : a=timeAxis (a 3)+(spatialPart a:Paper.Space) := by
  change a=timeAxis (a 3)+(a-timeAxis (a 3))
  abel

variable {u : ℝ} {K : HalfWord 3 u→HalfWord 3 u→ℂ}
  {S : YM.Kernel.Gram K} {h : CorrelationInput 3 u K}
  (F : TranslationFlow S h.translations)

/-- The actual translation by a, combining time a_3 and the transverse
component in Paper.Target. No second Hilbert or quantum field is selected. -/
def translation (a : Paper.Space) : S.H→L[ℂ] S.H :=
  realTime F (a 3)*F.U (spatialPart a)

@[simp] theorem translation_zero : translation F 0=1 := by
  rw [translation,show (0:Paper.Space) 3=0 from rfl,spatialPart_zero,realTime_zero,F.space_zero]
  rfl

theorem translation_add (a b : Paper.Space) :
    translation F (a+b)=translation F a*translation F b := by
  rw [translation,show (a+b) 3=a 3+b 3 from rfl,spatialPart_add,realTime_add,F.space_add]
  change (realTime F (a 3)*realTime F (b 3))*(F.U (spatialPart a)*F.U (spatialPart b)) =
    (realTime F (a 3)*F.U (spatialPart a))*(realTime F (b 3)*F.U (spatialPart b))
  rw [mul_assoc,←mul_assoc (realTime F (b 3)),(realTime_space_comm F (b 3) (spatialPart a)).eq,
    mul_assoc,←mul_assoc]

theorem translation_comm (a b : Paper.Space) :
    Commute (translation F a) (translation F b) := by
  change translation F a*translation F b=translation F b*translation F a
  rw [←translation_add,add_comm,translation_add]

theorem translation_isometry (a : Paper.Space) (x : S.H) :
    ‖translation F a x‖=‖x‖ := by
  change ‖realTime F (a 3) (F.U (spatialPart a) x)‖=‖x‖
  rw [realTime_isometry,F.space_norm_preserving]

theorem translation_inverse (a : Paper.Space) :
    translation F (-a)*translation F a=1 ∧ translation F a*translation F (-a)=1 := by
  rw [←translation_add,←translation_add,neg_add_cancel,add_neg_cancel,translation_zero]
  exact ⟨rfl,rfl⟩

theorem translation_star (a : Paper.Space) : star (translation F a)=translation F (-a) := by
  have h : star (translation F a)*translation F a=1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (translation_isometry F a)
  calc
    _ = star (translation F a)*1 := (mul_one _).symm
    _ = star (translation F a)*(translation F a*translation F (-a)) := by rw [(translation_inverse F a).2]
    _ = _ := by rw [←mul_assoc,h,one_mul]

theorem translation_unitary (a : Paper.Space) : translation F a∈unitary (S.H→L[ℂ] S.H) := by
  rw [Unitary.mem_iff,translation_star]
  exact translation_inverse F a

theorem translation_timeAxis (t : ℝ) :
    translation F (timeAxis t)=realTime F t := by
  rw [translation,timeAxis_at_time,spatialPart_timeAxis,F.space_zero]
  exact mul_one _

theorem translation_tangent (v : spacePart) : translation F (v:Paper.Space)=F.U v := by
  rw [translation,show (v:Paper.Space) 3=0 from v.property,realTime_zero,spatialPart_tangent,one_mul]

theorem translation_strong (x : S.H) : Continuous (fun a=>translation F a x) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ht : Continuous (fun b : Paper.Space=>realTime F (b 3) (F.U (spatialPart a) x)) :=
    (realTime_strong F _).comp (by fun_prop)
  have hs : Continuous (fun b : Paper.Space=>F.U (spatialPart b) x) :=
    (F.space_strong x).comp spatialPart_continuous
  have ht' := Metric.tendsto_nhds.1 (ht.continuousAt (x:=a)).tendsto (ε/2) (by positivity)
  have hs' := Metric.tendsto_nhds.1 (hs.continuousAt (x:=a)).tendsto (ε/2) (by positivity)
  filter_upwards [ht',hs'] with b hb hc
  have his : dist (realTime F (b 3) (F.U (spatialPart b) x))
      (realTime F (b 3) (F.U (spatialPart a) x)) =
      dist (F.U (spatialPart b) x) (F.U (spatialPart a) x) := by
    simp only [dist_eq_norm,←map_sub,realTime_isometry]
  change dist (realTime F (b 3) (F.U (spatialPart b) x))
    (realTime F (a 3) (F.U (spatialPart a) x))<ε
  have hh := dist_triangle (realTime F (b 3) (F.U (spatialPart b) x))
    (realTime F (b 3) (F.U (spatialPart a) x))
    (realTime F (a 3) (F.U (spatialPart a) x))
  rw [his] at hh
  linarith

/-- Exact translation part of the Target's unitary equivalence type. -/
def translationEquiv (a : Paper.Space) : S.H ≃ₗᵢ[ℂ] S.H :=
  LinearIsometryEquiv.ofSurjective
    ⟨(translation F a).toLinearMap,translation_isometry F a⟩
    (fun x=>⟨translation F (-a) x,by
      change translation F a (translation F (-a) x)=x
      rw [←mul_apply_eq_comp,(translation_inverse F a).2,one_apply_eq_self]⟩)

@[simp] theorem translationEquiv_apply (a : Paper.Space) (x : S.H) :
    translationEquiv F a x=translation F a x := rfl

theorem translationEquiv_add (a b : Paper.Space) :
    translationEquiv F (a+b)=(translationEquiv F b).trans (translationEquiv F a) := by
  ext x
  simp only [translationEquiv_apply,LinearIsometryEquiv.trans_apply,translation_add,mul_apply_eq_comp]

theorem translationEquiv_strong (x : S.H) : Continuous (fun a=>translationEquiv F a x) := by
  simpa only [translationEquiv_apply] using translation_strong F x

theorem translation_fixed_word_vacuum (v : S.H)
    (ht : ∀t : ℝ≥0,F.E t v=v) (hs : ∀a,F.U a v=v) (a : Paper.Space) :
    translation F a v=v := by
  change realTime F (a 3) (F.U (spatialPart a) v)=v
  rw [hs,realTime_fixed_vector F v ht]

end Step19Prep.Spacetime
