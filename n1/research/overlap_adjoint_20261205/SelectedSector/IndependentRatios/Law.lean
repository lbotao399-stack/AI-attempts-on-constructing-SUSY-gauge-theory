import IndependentRatios.Through

/-! Two local functions under the same real Gaussian or complex tilted density. The sets of arguments can be strict supersets, including empty sets. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I] {C : Matrix I I ℝ} {β : ℂ}
  {s t : Finset I} {f h : (I → ℝ) → ℂ}
  (p : C.PosDef) (d : ∀ i ∈ s, ∀ j ∈ t, C i j = 0)

include p d in
theorem complex (hb : 0 < β.re) (u : depends s f) (v : depends t h)
    (hf : Measurable f) (hh : Measurable h)
    (a : Integrable fun z => originalJoinedDensity944 C⁻¹ β z * f z)
    (b : Integrable fun z => originalJoinedDensity944 C⁻¹ β z * h z) :
    let Q := originalJoinedDensity944 C⁻¹ β
    Integrable (fun z => Q z * (f z * h z)) ∧
      (∫ z, Q z * (f z * h z)) = (∫ z, Q z * f z) * (∫ z, Q z * h z) := by
  obtain ⟨F,m,e⟩ := through u hf
  obtain ⟨H,n,w⟩ := through v hh
  rw [e] at a
  rw [w] at b
  rw [e,w]
  exact joint p (Function.Embedding.subtype (· ∈ s)) (Function.Embedding.subtype (· ∈ t))
    (fun i j => d i i.property j j.property) hb m n a b

include p in
theorem unit (hf : Measurable f) :
    Integrable (fun z => originalJoinedDensity944 C⁻¹ 1 z * f z) ↔
      Integrable f (originalGaussianMeasure944 C⁻¹) := by
  rw [GaussianProjection.integrability p.inv (by norm_num) hf,Complex.one_re,one_smul]

include p in
theorem integral_unit (f : (I → ℝ) → ℂ) :
    (∫ z, originalJoinedDensity944 C⁻¹ 1 z * f z) = ∫ z, f z ∂originalGaussianMeasure944 C⁻¹ := by
  simpa only [one_pow,one_smul,inv_one,Complex.ofReal_one] using
    (GaussianProjection.real_read p.inv (g:=1) zero_lt_one f).symm

include p d in
theorem law (u : depends s f) (v : depends t h) (hf : Measurable f) (hh : Measurable h)
    (a : Integrable f (originalGaussianMeasure944 C⁻¹))
    (b : Integrable h (originalGaussianMeasure944 C⁻¹)) :
    let ν := originalGaussianMeasure944 C⁻¹
    Integrable (fun z => f z * h z) ν ∧
      (∫ z, f z * h z ∂ν) = (∫ z, f z ∂ν) * (∫ z, h z ∂ν) := by
  have w := complex p d (β:=1) (by norm_num) u v hf hh ((unit p hf).mpr a) ((unit p hh).mpr b)
  refine ⟨(unit p (hf.mul hh)).mp w.1,?_⟩
  rw [← integral_unit p (fun z => f z * h z),← integral_unit p f,← integral_unit p h]
  exact w.2

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.complex
#print axioms XuGap.IndependentRatios.unit
#print axioms XuGap.IndependentRatios.integral_unit
#print axioms XuGap.IndependentRatios.law
