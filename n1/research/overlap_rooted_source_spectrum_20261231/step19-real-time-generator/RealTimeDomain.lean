import PhaseFTC

/-! The generated real-time unitary group has exactly the previously
constructed Euclidean selfadjoint energy H as its generator, with the
specified +i sign. The domain is not just an unspecified core. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra
open Filter Set Paper.CanonicalOS Step19Prep.Generator
namespace Step19Prep.Spectral
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

theorem realTime_generator_derivative (x : (generator F).domain) :
    HasDerivAt (fun t=>realTime F t (x:S.H))
      (Complex.I • generator F x) 0 := by
  let y := generator F x+(x:S.H)
  have h := realTime_range_derivative F y
  have hy : resolvent F y=(x:S.H) := resolvent_left_inverse F x
  rw [hy,show y-(x:S.H)=generator F x by dsimp [y]; abel] at h
  exact h

theorem realTime_domain_of_derivative (x v : S.H)
    (hv : HasDerivAt (fun t=>realTime F t x) v 0) :
    ∃ y : (generator F).domain,(y:S.H)=x ∧ v=Complex.I • generator F y := by
  have hA := realTime_range_derivative F x
  have hB := ((resolvent F).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  have hcomm : (fun t=>resolvent F (realTime F t x)) =
      (fun t=>realTime F t (resolvent F x)) := by
    funext t
    exact (congrArg (fun A : S.H→L[ℂ] S.H=>A x) (realTime_resolvent_comm F t).eq).symm
  have hB' : HasDerivAt (fun t=>realTime F t (resolvent F x)) (resolvent F v) 0 := by
    change HasDerivAt (fun t=>resolvent F (realTime F t x)) (resolvent F v) 0 at hB
    rw [hcomm] at hB
    exact hB
  have hEq : resolvent F v=Complex.I • (x-resolvent F x) := hB'.deriv.symm.trans hA.deriv
  have hr : resolvent F (x-Complex.I • v)=x := by
    rw [map_sub,map_smul,hEq,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
    abel
  obtain ⟨y,hy,hyy⟩ := resolvent_right_inverse F (x-Complex.I • v)
  rw [hr] at hy
  refine ⟨y,hy,?_⟩
  have hE : generator F y=-(Complex.I • v) := by
    rw [hy] at hyy
    rw [sub_eq_add_neg,add_comm x] at hyy
    exact add_right_cancel hyy
  rw [hE,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

theorem realTime_domain_iff (x : S.H) :
    x∈(generator F).domain ↔ ∃ v:S.H,HasDerivAt (fun t=>realTime F t x) v 0 := by
  constructor
  · intro hx
    exact ⟨_,realTime_generator_derivative F ⟨x,hx⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨y,hy,_⟩ := realTime_domain_of_derivative F x v hv
    rw [←hy]
    exact y.property


/-- The same generator-domain vectors are transported by the real-time
group, and H commutes with that group on its actual domain. -/
theorem realTime_generator_domain (t : ℝ) (x : (generator F).domain) :
    ∃ y : (generator F).domain,(y:S.H)=realTime F t (x:S.H) ∧
      generator F y=realTime F t (generator F x) := by
  let z := generator F x+(x:S.H)
  obtain ⟨y,hy,hHz⟩ := resolvent_right_inverse F (realTime F t z)
  have hcomm := congrArg (fun A:S.H→L[ℂ] S.H=>A z) (realTime_resolvent_comm F t).eq
  change realTime F t (resolvent F z)=resolvent F (realTime F t z) at hcomm
  have hx : resolvent F z=(x:S.H) := resolvent_left_inverse F x
  rw [hx] at hcomm
  have he : (y:S.H)=realTime F t (x:S.H) := hy.trans hcomm.symm
  refine ⟨y,he,?_⟩
  rw [he] at hHz
  change generator F y+realTime F t (x:S.H)=realTime F t (generator F x+(x:S.H)) at hHz
  rw [map_add] at hHz
  exact add_right_cancel hHz

/-- In particular the actual normalized OS vacuum, already known to be
fixed by E(t), is fixed by the constructed real-time unitary group. -/
theorem realTime_fixed_vector (v : S.H) (hv : ∀t : ℝ≥0,F.E t v=v) (t : ℝ) :
    realTime F t v=v := by
  obtain ⟨x,hx,hHx⟩ := fixed_vector_generator_zero F v hv
  have hr := resolvent_left_inverse F x
  rw [hHx,zero_add,hx] at hr
  have h := realTime_range_integral F v t
  rw [hr,sub_self] at h
  simp only [map_zero,intervalIntegral.integral_zero,smul_zero] at h
  exact sub_eq_zero.mp h

end Step19Prep.Spectral
