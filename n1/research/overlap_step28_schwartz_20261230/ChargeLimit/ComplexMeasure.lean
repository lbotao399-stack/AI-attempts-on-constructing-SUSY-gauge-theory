import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import ChargeLimit.Accretive

/-! A complex version of the compact Riesz representation needed
for the vector state on the commutative vacuum algebra. -/
noncomputable section
open MeasureTheory CompactlySupported CompactlySupportedContinuousMap
open scoped ComplexConjugate
namespace ChargeLimit.Spectral
variable {K : Type} [TopologicalSpace K]

def realIn (f : C(K,ℝ)) : C(K,ℂ) := ⟨fun t => f t,Complex.continuous_ofReal.comp f.continuous⟩

lemma realIn_apply (f : C(K,ℝ)) (t : K) : realIn f t = (f t:ℂ) := rfl

variable (L : C(K,ℂ) →ₗ[ℂ] ℂ) (hp : ∀ f, 0 ≤ (L (star f * f)).re)

include hp in
lemma realIn_mono (f g : C(K,ℝ)) (h : ∀ t, f t ≤ g t) :
    (L (realIn f)).re ≤ (L (realIn g)).re := by
  let r : C(K,ℝ) := ⟨fun t => Real.sqrt (g t - f t),
    Real.continuous_sqrt.comp (g.continuous.sub f.continuous)⟩
  have he : star (realIn r) * realIn r = realIn g - realIn f := by
    ext t
    change star ((r t:ℝ):ℂ) * (r t:ℂ) = (g t:ℂ) - f t
    rw [Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,
      show r t ^ 2 = g t - f t from Real.sq_sqrt (sub_nonneg.mpr (h t)),Complex.ofReal_sub]
  have hx := hp (realIn r)
  rwa [he,map_sub,Complex.sub_re,sub_nonneg] at hx

def realFunctional (hp : ∀ f, 0 ≤ (L (star f * f)).re) : C_c(K,ℝ) →ₚ[ℝ] ℝ where
  toFun f := (L (realIn f.toContinuousMap)).re
  map_add' f g := by
    have he : realIn (f+g).toContinuousMap = realIn f.toContinuousMap + realIn g.toContinuousMap :=
      ContinuousMap.ext fun t => Complex.ofReal_add (f t) (g t)
    rw [he,map_add,Complex.add_re]
  map_smul' c f := by
    have he : realIn (c • f).toContinuousMap = (c:ℂ) • realIn f.toContinuousMap :=
      ContinuousMap.ext fun t => Complex.ofReal_mul c (f t)
    rw [he,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
    rfl
  monotone' _ _ h := realIn_mono L hp _ _ h

variable [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def lawOf (hp : ∀ f, 0 ≤ (L (star f * f)).re) : Measure K :=
  RealRMK.rieszMeasure (realFunctional L hp)

instance : IsFiniteMeasure (lawOf L hp) := by unfold lawOf; infer_instance

lemma lawOf_real (f : C(K,ℝ)) :
    (∫ t, f t ∂lawOf L hp) = (L (realIn f)).re :=
  RealRMK.integral_rieszMeasure (realFunctional L hp) (continuousMapEquiv f)

lemma lawOf_probability (hu : L 1 = 1) : IsProbabilityMeasure (lawOf L hp) := by
  have he := lawOf_real L hp 1
  rw [show realIn (1:C(K,ℝ)) = 1 by ext t; exact Complex.ofReal_one,hu] at he
  simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one,Complex.one_re] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

lemma lawOf_complex (hs : ∀ f, L (star f) = star (L f)) (f : C(K,ℂ)) :
    (∫ t, f t ∂lawOf L hp) = L f := by
  have hh (g : C(K,ℝ)) : (∫ t, realIn g t ∂lawOf L hp) = L (realIn g) := by
    simp_rw [realIn_apply]
    rw [integral_complex_ofReal,lawOf_real]
    have he : star (realIn g) = realIn g := ContinuousMap.ext fun t => Complex.conj_ofReal (g t)
    have hi := hs (realIn g)
    rw [he,Complex.star_def] at hi
    exact (Complex.conj_eq_iff_re.mp hi.symm)
  let a : C(K,ℝ) := ⟨fun t => (f t).re,Complex.continuous_re.comp f.continuous⟩
  let b : C(K,ℝ) := ⟨fun t => (f t).im,Complex.continuous_im.comp f.continuous⟩
  have he : f = realIn a + Complex.I • realIn b := by
    apply ContinuousMap.ext
    intro t
    change f t = ((f t).re:ℂ) + Complex.I * (f t).im
    rw [mul_comm,Complex.re_add_im]
  have hi (g : C(K,ℂ)) : Integrable g (lawOf L hp) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,map_add,map_smul]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply]
  have hb : Integrable (fun t => Complex.I • realIn b t) (lawOf L hp) :=
    (hi (realIn b)).smul Complex.I
  rw [integral_add (hi (realIn a)) hb,integral_smul,hh,hh]

end ChargeLimit.Spectral
