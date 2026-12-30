import DirectionalMomentum

/-! Four actual coordinate momenta, exact shared dense translation-invariant
strong differentiability domain, and time-momentum identification with
the prior Euclidean energy; not yet a field word domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra Interval
open Filter Set MeasureTheory Step18.Canonical Step19Prep.Actual Paper.CanonicalOS
namespace Step19Prep.Spacetime
open Step19Prep.Spectral Step19Prep.Generator
variable {u : ℝ} {K : HalfWord 3 u→HalfWord 3 u→ℂ}
  {S : YM.Kernel.Gram K} {h : CorrelationInput 3 u K}
  (F : TranslationFlow S h.translations)

def coordinate (μ : Fin 4) : Paper.Space := EuclideanSpace.single μ 1

theorem coordinate_time (t : ℝ) : t • coordinate 3=timeAxis t := by
  ext i
  by_cases hi : i=(3:Fin 4) <;> simp [coordinate,timeAxis,hi]

theorem orbit_time (x : S.H) : orbit F (coordinate 3) x=(fun t=>realTime F t x) := by
  funext t
  rw [orbit,directionFlow,coordinate_time,translation_timeAxis]

theorem time_domain_eq : directionDomain F (coordinate 3)=(generator F).domain := by
  ext x
  change (∃ v:S.H,HasDerivAt (orbit F (coordinate 3) x) v 0) ↔
    x ∈ (generator F).domain
  rw [orbit_time]
  exact (realTime_domain_iff F x).symm

/-- Exact graph equality along the time direction of the actual Target.
No separate positive-energy operator introduced. -/
theorem time_momentum_exact (x : (momentum F (coordinate 3)).domain) :
    ∃ y : (generator F).domain,(y:S.H)=x ∧ generator F y=momentum F (coordinate 3) x := by
  have hd := momentum_derivative F (coordinate 3) x
  rw [orbit_time] at hd
  obtain ⟨y,hy,hv⟩ := realTime_domain_of_derivative F _ _ hd
  refine ⟨y,hy,?_⟩
  have h := congrArg (fun a:S.H=>-Complex.I • a) hv
  simpa only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using h.symm

theorem time_momentum_nonneg (x : (momentum F (coordinate 3)).domain) :
    0≤(inner ℂ (x:S.H) (momentum F (coordinate 3) x)).re := by
  obtain ⟨y,hy,hP⟩ := time_momentum_exact F x
  rw [←hy,←hP]
  exact generator_nonneg F y

/-- Literal Target derivative expression when its translation component
is realized by this actual group, with lower index μ. -/
theorem coordinate_momentum_target (μ : Fin 4) (x : (momentum F (coordinate μ)).domain) :
    momentum F (coordinate μ) x=-Complex.I • deriv
      (fun t:ℝ=>translationEquiv F (t • EuclideanSpace.single μ 1) (x:S.H)) 0 := rfl

theorem weighted_translation_comm (d a : Paper.Space) (x : S.H) (t : ℝ) :
    weighted F d (translation F a x) t=translation F a (weighted F d x t) := by
  simp only [weighted,orbit,directionFlow,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
  rw [←mul_apply_eq_comp,(translation_comm F (t • d) a).eq,mul_apply_eq_comp]

theorem average_translation_comm (d a : Paper.Space) :
    Commute (dirAverage F d) (translation F a) := by
  change dirAverage F d*translation F a=translation F a*dirAverage F d
  ext x
  change dirAverage F d (translation F a x)=translation F a (dirAverage F d x)
  rw [dirAverage_apply,dirAverage_apply]
  simp_rw [weighted_translation_comm]
  exact (translation F a).intervalIntegral_comp_comm (weighted_integrable F d x _ _)

theorem direction_deriv_comm (d : Paper.Space) (A : S.H→L[ℂ] S.H)
    (hA : ∀ a,Commute A (translation F a)) (x v : S.H)
    (hx : HasDerivAt (orbit F d x) v 0) :
    HasDerivAt (orbit F d (A x)) (A v) 0 := by
  have hh := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hx
  change HasDerivAt (fun t=>A (orbit F d x t)) (A v) 0 at hh
  have he : (fun t=>A (orbit F d x t))=orbit F d (A x) := funext fun t=>by
    change A (translation F (t • d) x)=translation F (t • d) (A x)
    exact congrArg (fun C:S.H→L[ℂ] S.H=>C x) (hA (t • d)).eq
  rw [he] at hh
  exact hh

theorem directionDomain_preserved (d : Paper.Space) (A : S.H→L[ℂ] S.H)
    (hA : ∀a,Commute A (translation F a)) {x : S.H}
    (hx : x∈directionDomain F d) : A x∈directionDomain F d := by
  obtain ⟨v,hv⟩ := hx
  exact ⟨A v,direction_deriv_comm F d A hA x v hv⟩

theorem momentum_comm_on_domain (d : Paper.Space) (A : S.H→L[ℂ] S.H)
    (hA : ∀a,Commute A (translation F a)) (x : (momentum F d).domain) :
    ∃ y : (momentum F d).domain,(y:S.H)=A x ∧ momentum F d y=A (momentum F d x) := by
  let y : (momentum F d).domain := ⟨A x,directionDomain_preserved F d A hA x.property⟩
  have hh := direction_deriv_comm F d A hA _ _ (momentum_derivative F d x)
  rw [map_smul] at hh
  have hd := momentum_derivative F d y
  change HasDerivAt (orbit F d (A x)) (Complex.I • momentum F d y) 0 at hd
  have he := hd.deriv.symm.trans hh.deriv
  have he' := congrArg (fun z:S.H=>-Complex.I • z) he
  have hfinal : momentum F d y=A (momentum F d x) := by
    simpa only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using he'
  exact ⟨y,rfl,hfinal⟩

def commonDomain : Submodule ℂ S.H := ⨅ μ : Fin 4,directionDomain F (coordinate μ)

theorem commonDomain_mem (x : S.H) :
    x∈commonDomain F ↔ ∀ μ : Fin 4,x∈directionDomain F (coordinate μ) := by
  rw [commonDomain,Submodule.mem_iInf]

def fourAverage : S.H→L[ℂ] S.H :=
  dirAverage F (coordinate 0)*
  (dirAverage F (coordinate 1)*
  (dirAverage F (coordinate 2)*dirAverage F (coordinate 3)))

theorem fourAverage_dense : DenseRange (fourAverage F) := by
  unfold fourAverage
  exact (dirAverage_dense F (coordinate 0)).comp
    ((dirAverage_dense F (coordinate 1)).comp
      ((dirAverage_dense F (coordinate 2)).comp
        (dirAverage_dense F (coordinate 3)) (dirAverage F (coordinate 2)).continuous)
      (dirAverage F (coordinate 1)).continuous)
    (dirAverage F (coordinate 0)).continuous

theorem averageDomain_mem (d : Paper.Space) (x : S.H) :
    dirAverage F d x∈directionDomain F d := ⟨_,dirAverage_deriv F d x⟩

theorem fourAverage_mem (x : S.H) : fourAverage F x∈commonDomain F := by
  rw [commonDomain_mem]
  intro μ
  unfold fourAverage
  simp only [mul_apply_eq_comp]
  fin_cases μ
  · exact averageDomain_mem F _ _
  · apply directionDomain_preserved F _ _ (average_translation_comm F _)
    exact averageDomain_mem F _ _
  · apply directionDomain_preserved F _ _ (average_translation_comm F _)
    apply directionDomain_preserved F _ _ (average_translation_comm F _)
    exact averageDomain_mem F _ _
  · apply directionDomain_preserved F _ _ (average_translation_comm F _)
    apply directionDomain_preserved F _ _ (average_translation_comm F _)
    apply directionDomain_preserved F _ _ (average_translation_comm F _)
    exact averageDomain_mem F _ _

theorem commonDomain_dense : Dense (commonDomain F : Set S.H) := by
  apply (fourAverage_dense F).mono
  rintro _ ⟨x,rfl⟩
  exact fourAverage_mem F x

theorem commonDomain_translation (a : Paper.Space) {x : S.H}
    (hx : x∈commonDomain F) : translationEquiv F a x∈commonDomain F := by
  rw [translationEquiv_apply,commonDomain_mem] at *
  intro μ
  exact directionDomain_preserved F _ _ (translation_comm F a) (hx μ)

end Step19Prep.Spacetime
