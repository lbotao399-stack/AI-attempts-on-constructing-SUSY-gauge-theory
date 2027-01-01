import SpacetimeTranslation

/-! Actual one-parameter directions of Paper.Space. Adapt the finite
weighted orbit integral proof in step19-generator to the now constructed
all-real-time unitary translation representation (same Hilbert); unlike
that earlier semigroup proof, the shifted derivative is two-sided. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra Interval ComplexConjugate
open Filter Set MeasureTheory Step18.Canonical Step19Prep.Actual Paper.CanonicalOS
namespace Step19Prep.Spacetime
variable {u : ℝ} {K : HalfWord 3 u→HalfWord 3 u→ℂ}
  {S : YM.Kernel.Gram K} {h : CorrelationInput 3 u K}
  (F : TranslationFlow S h.translations)

def directionFlow (d : Paper.Space) (t : ℝ) : S.H→L[ℂ] S.H := translation F (t • d)

@[simp] theorem directionFlow_zero (d : Paper.Space) : directionFlow F d 0=1 := by
  simp [directionFlow]

theorem directionFlow_add (d : Paper.Space) (s t : ℝ) :
    directionFlow F d (s+t)=directionFlow F d s*directionFlow F d t := by
  rw [directionFlow,add_smul,translation_add]
  rfl

theorem directionFlow_rev (d : Paper.Space) (t : ℝ) :
    directionFlow F (-d) t=directionFlow F d (-t) := by
  simp [directionFlow,smul_neg,neg_smul]

theorem directionFlow_adjoint (d : Paper.Space) (t : ℝ) :
    (directionFlow F d t).adjoint=directionFlow F (-d) t := by
  change star (translation F (t • d))=translation F (t • (-d))
  rw [translation_star,smul_neg]

theorem directionFlow_norm (d : Paper.Space) (t : ℝ) : ‖directionFlow F d t‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖translation F (t • d) x‖≤1*‖x‖
  rw [translation_isometry,one_mul]

def orbit (d : Paper.Space) (x : S.H) (t : ℝ) : S.H := directionFlow F d t x

theorem orbit_continuous (d : Paper.Space) (x : S.H) : Continuous (orbit F d x) :=
  (translation_strong F x).comp (by fun_prop)

@[simp] theorem orbit_zero (d : Paper.Space) (x : S.H) : orbit F d x 0=x := by
  simp [orbit]

def weighted (d : Paper.Space) (x : S.H) (t : ℝ) : S.H :=
  Real.exp (-t) • orbit F d x t

theorem weighted_continuous (d : Paper.Space) (x : S.H) : Continuous (weighted F d x) :=
  (Real.continuous_exp.comp continuous_id.neg).smul (orbit_continuous F d x)

theorem weighted_integrable (d : Paper.Space) (x : S.H) (a b : ℝ) :
    IntervalIntegrable (weighted F d x) volume a b :=
  (weighted_continuous F d x).intervalIntegrable a b

theorem weighted_add (d : Paper.Space) (x y : S.H) (t : ℝ) :
    weighted F d (x+y) t=weighted F d x t+weighted F d y t := by
  simp [weighted,orbit,map_add,smul_add]

theorem weighted_smul (d : Paper.Space) (c : ℂ) (x : S.H) (t : ℝ) :
    weighted F d (c • x) t=c • weighted F d x t := by
  simp only [weighted,orbit,map_smul]
  rw [smul_comm]

theorem weighted_bound (d : Paper.Space) (x : S.H) {t : ℝ} (ht : 0≤t) :
    ‖weighted F d x t‖≤‖x‖ := by
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,orbit,directionFlow,
    translation_isometry]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

def dirAverageLinear (d : Paper.Space) : S.H→ₗ[ℂ] S.H where
  toFun x := ∫ t in (0:ℝ)..1,weighted F d x t
  map_add' x y := by
    simp_rw [weighted_add]
    exact intervalIntegral.integral_add (weighted_integrable F d x _ _)
      (weighted_integrable F d y _ _)
  map_smul' c x := by
    simp_rw [weighted_smul]
    exact intervalIntegral.integral_smul c _

theorem dirAverage_bound (d : Paper.Space) (x : S.H) :
    ‖dirAverageLinear F d x‖≤1*‖x‖ := by
  change ‖∫ t in (0:ℝ)..1,weighted F d x t‖≤_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=‖x‖) (f:=weighted F d x) (fun t ht=>by
      rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact weighted_bound F d x ht.1.le)
  simpa using h

def dirAverage (d : Paper.Space) : S.H→L[ℂ] S.H :=
  (dirAverageLinear F d).mkContinuous 1 (dirAverage_bound F d)

@[simp] theorem dirAverage_apply (d : Paper.Space) (x : S.H) :
    dirAverage F d x=∫ t in (0:ℝ)..1,weighted F d x t := rfl

def dirEdge (d : Paper.Space) : S.H→L[ℂ] S.H :=
  1-Real.exp (-1) • directionFlow F d 1

theorem dirEdge_isUnit (d : Paper.Space) : IsUnit (dirEdge F d) := by
  unfold dirEdge
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (directionFlow_norm F d 1))
    (Real.exp_lt_one_iff.mpr (by norm_num))

@[simp] theorem dirEdge_apply (d : Paper.Space) (x : S.H) :
    dirEdge F d x=x-Real.exp (-1) • directionFlow F d 1 x := rfl

theorem weighted_shift (d : Paper.Space) (x : S.H) (s t : ℝ) :
    directionFlow F d s (weighted F d x t)=Real.exp s • weighted F d x (t+s) := by
  simp only [weighted,orbit]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) (Real.exp (-t)),map_smul]
  rw [add_comm t s,directionFlow_add,mul_apply_eq_comp,smul_smul,←Real.exp_add]
  rw [←RCLike.real_smul_eq_coe_smul (K:=ℂ) (Real.exp (-t))]
  congr 1
  congr 1
  ring

theorem dirAverage_shift (d : Paper.Space) (x : S.H) (s : ℝ) :
    orbit F d (dirAverage F d x) s=
      Real.exp s • ∫ r in s..(s+1),weighted F d x r := by
  rw [orbit,dirAverage_apply,←(directionFlow F d s).intervalIntegral_comp_comm
    (weighted_integrable F d x _ _)]
  rw [intervalIntegral.integral_congr (g:=fun t=>Real.exp s • weighted F d x (t+s))]
  · rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_add_right]
    simp [add_comm]
  · intro t _
    exact weighted_shift F d x s t

private theorem primitive_deriv (d : Paper.Space) (x : S.H) (a t : ℝ) :
    HasDerivAt (fun u=>∫ r in a..u,weighted F d x r) (weighted F d x t) t :=
  intervalIntegral.integral_hasDerivAt_right (weighted_integrable F d x a t)
    (weighted_continuous F d x).aestronglyMeasurable.stronglyMeasurableAtFilter
    (weighted_continuous F d x).continuousAt

private theorem shiftedIntegral (d : Paper.Space) (x : S.H) (s : ℝ) :
    (∫ r in s..(s+1),weighted F d x r)=
    (∫ r in (0:ℝ)..(s+1),weighted F d x r)-(∫ r in (0:ℝ)..s,weighted F d x r) := by
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (weighted_integrable F d x 0 s) (weighted_integrable F d x s (s+1)),add_sub_cancel_left]

theorem shiftedIntegral_deriv (d : Paper.Space) (x : S.H) :
    HasDerivAt (fun s=>∫ r in s..(s+1),weighted F d x r)
      (weighted F d x 1-weighted F d x 0) 0 := by
  have h1' : HasDerivAt (fun u=>∫ r in (0:ℝ)..u,weighted F d x r)
      (weighted F d x 1) (id (0:ℝ)+1) := by simpa using primitive_deriv F d x 0 1
  have h1 := h1'.scomp 0 ((hasDerivAt_id (0:ℝ)).add_const 1)
  have h2 := primitive_deriv F d x 0 0
  have h := h1.sub h2
  simp only [Function.comp_def,id_eq,one_smul] at h
  change HasDerivAt (fun s=>(∫ r in (0:ℝ)..s+1,weighted F d x r)-
    (∫ r in (0:ℝ)..s,weighted F d x r)) _ 0 at h
  simp_rw [←shiftedIntegral F d x] at h
  exact h

@[simp] theorem weighted_zero (d : Paper.Space) (x : S.H) : weighted F d x 0=x := by simp [weighted]
@[simp] theorem weighted_one (d : Paper.Space) (x : S.H) :
    weighted F d x 1=Real.exp (-1) • directionFlow F d 1 x := rfl

theorem dirAverage_deriv (d : Paper.Space) (x : S.H) :
    HasDerivAt (orbit F d (dirAverage F d x)) (dirAverage F d x-dirEdge F d x) 0 := by
  have he := (Real.hasDerivAt_exp 0).smul (shiftedIntegral_deriv F d x)
  simp only [Real.exp_zero,one_smul,zero_add,weighted_one,weighted_zero,dirEdge_apply] at he ⊢
  have hD : HasDerivAt (fun t=>Real.exp t • ∫ r in t..(t+1),weighted F d x r)
      (dirAverage F d x-(x-Real.exp (-1) • directionFlow F d 1 x)) 0 := by
    rw [dirAverage_apply]
    convert he using 1 <;> abel
  have hfun : orbit F d (dirAverage F d x)=
    (fun t=>Real.exp t • ∫ r in t..(t+1),weighted F d x r) := funext (dirAverage_shift F d x)
  rw [hfun]
  exact hD

theorem dirEdge_injective (d : Paper.Space) : Function.Injective (dirEdge F d) := by
  obtain ⟨u,hu⟩ := dirEdge_isUnit F d
  intro x y h
  rw [←hu] at h
  have he (z : S.H) : (↑u⁻¹ : S.H→L[ℂ] S.H) ((u:S.H→L[ℂ] S.H) z)=z := by
    have hz := congrArg (fun A:S.H→L[ℂ] S.H=>A z) (u.inv_mul)
    simpa only [mul_apply_eq_comp,one_apply_eq_self] using hz
  rw [←he x,←he y,h]

theorem dirEdge_surjective (d : Paper.Space) : Function.Surjective (dirEdge F d) := by
  obtain ⟨u,hu⟩ := dirEdge_isUnit F d
  intro z
  refine ⟨(↑u⁻¹:S.H→L[ℂ] S.H) z,?_⟩
  rw [←hu]
  have hz := congrArg (fun A:S.H→L[ℂ] S.H=>A z) (u.mul_inv)
  simpa only [mul_apply_eq_comp,one_apply_eq_self] using hz

theorem dirAverage_injective (d : Paper.Space) : Function.Injective (dirAverage F d) := by
  have hzero (x : S.H) (hx : dirAverage F d x=0) : x=0 := by
    have hd := dirAverage_deriv F d x
    rw [hx,zero_sub] at hd
    have he : orbit F d (0:S.H)=fun _=>0 := funext fun t=>by simp [orbit]
    rw [he] at hd
    have hz := hd.deriv.symm.trans (hasDerivAt_const (0:ℝ) (0:S.H)).deriv
    exact dirEdge_injective F d (by rw [neg_eq_zero.mp hz,map_zero])
  intro x y h
  apply sub_eq_zero.mp
  exact hzero (x-y) (by rw [map_sub,h,sub_self])

theorem weighted_inner_adjoint (d : Paper.Space) (x y : S.H) (t : ℝ) :
    inner ℂ (weighted F d x t) y=inner ℂ x (weighted F (-d) y t) := by
  simp only [weighted,orbit,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_left,inner_smul_real_right]
  rw [←ContinuousLinearMap.adjoint_inner_right,directionFlow_adjoint]

theorem dirAverage_inner_right (d : Paper.Space) (x y : S.H) :
    inner ℂ x (dirAverage F d y)=∫ t in (0:ℝ)..1,inner ℂ x (weighted F d y t) := by
  rw [dirAverage_apply]
  exact ((innerSL ℂ x).intervalIntegral_comp_comm (weighted_integrable F d y _ _)).symm

theorem dirAverage_inner_adjoint (d : Paper.Space) (x y : S.H) :
    inner ℂ (dirAverage F d x) y=inner ℂ x (dirAverage F (-d) y) := by
  calc
    _ = conj (inner ℂ y (dirAverage F d x)) := (inner_conj_symm _ _).symm
    _ = conj (∫ t in (0:ℝ)..1,inner ℂ y (weighted F d x t)) :=
      congrArg conj (dirAverage_inner_right F d y x)
    _ = ∫ t in (0:ℝ)..1,conj (inner ℂ y (weighted F d x t)) :=
      intervalIntegral.intervalIntegral_conj.symm
    _ = ∫ t in (0:ℝ)..1,inner ℂ (weighted F d x t) y := by simp_rw [inner_conj_symm]
    _ = ∫ t in (0:ℝ)..1,inner ℂ x (weighted F (-d) y t) := by simp_rw [weighted_inner_adjoint]
    _ = _ := (dirAverage_inner_right F (-d) x y).symm

theorem dirAverage_adjoint (d : Paper.Space) :
    (dirAverage F d).adjoint=dirAverage F (-d) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,dirAverage_inner_adjoint]

theorem dirAverage_dense (d : Paper.Space) : DenseRange (dirAverage F d) := by
  change Dense ((dirAverage F d).range : Set S.H)
  have hk : (dirAverage F (-d)).ker=⊥ := LinearMap.ker_eq_bot.mpr (dirAverage_injective F (-d))
  have ho : (dirAverage F d).rangeᗮ=⊥ := by
    rw [ContinuousLinearMap.orthogonal_range,dirAverage_adjoint,hk]
  have hc : (dirAverage F d).range.topologicalClosure=⊤ := by
    rw [←Submodule.orthogonal_orthogonal_eq_closure,ho]
    simp
  apply dense_iff_closure_eq.mpr
  rw [←Submodule.topologicalClosure_coe,hc]
  simp

end Step19Prep.Spacetime
