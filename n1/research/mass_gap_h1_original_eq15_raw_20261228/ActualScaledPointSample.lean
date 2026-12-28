import XuGap.ActualPhysicalPointSample
import XuGap.ScaledField
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap

def actualScaleProfile (e : ℝ) (f : SpaceTest) : SpaceTest :=
  if h : e = 0 then 0 else (e^4:ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ Momentum e h).toContinuousLinearEquiv f

theorem actualScaleProfile_apply (e : ℝ) (he : 0<e) (f : SpaceTest) (x : Momentum) :
    actualScaleProfile e f x = (e^4:ℝ) • f (e • x) := by
  rw [actualScaleProfile,dif_neg he.ne']
  rfl

theorem actualScaleProfile_compact (e : ℝ) (he : 0<e) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f:Momentum→ℂ)) :
    HasCompactSupport (⇑(actualScaleProfile e f):Momentum→ℂ) := by
  unfold HasCompactSupport
  have hs : Function.support ⇑(actualScaleProfile e f) ⊆
      (fun y : Momentum => e⁻¹ • y) '' tsupport f := by
    intro x hx
    refine ⟨e • x,?_,?_⟩
    · apply subset_closure
      intro h
      apply hx
      rw [actualScaleProfile_apply e he f x,h,smul_zero]
    · change e⁻¹ • (e • x)=x
      rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  exact (hf.image (continuous_const.smul continuous_id)).of_isClosed_subset isClosed_closure
    (closure_minimal hs (hf.image (continuous_const.smul continuous_id)).isClosed)

theorem actualScaleProfile_integral (e : ℝ) (he : 0<e) (f : SpaceTest) (A : Momentum→ℂ) :
    (∫ y, actualScaleProfile e f y * A y) = ∫ x, f x * A (e⁻¹ • x) := by
  let G (x : Momentum) := f x * A (e⁻¹ • x)
  have hdim : Module.finrank ℝ Momentum=4 := by simp [Momentum,EuclideanSpace]
  have h := (volume : Measure Momentum).integral_comp_smul_of_nonneg G e (hR:=he.le)
  rw [hdim] at h
  have h' (y : Momentum) : actualScaleProfile e f y * A y = (e^4:ℝ) • G (e • y) := by
    unfold G
    rw [actualScaleProfile_apply e he f y,smul_mul_assoc,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  simp_rw [h',integral_smul,h,smul_smul,mul_inv_cancel₀ (pow_ne_zero 4 he.ne'),one_smul]
  rfl

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

theorem actualScaledPoint_sample (i : ι) {e E : ℝ} (he : 0<e) (hE : 0≤E)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (u v : H) :
    ⟪u, (∫ x, f x • physicalPoint (X.fields.form i) E (e⁻¹ • x)) v⟫_ℂ =
      ⟪((S.input E).includeBand u:H),
        ((X.fields.smear i (actualScaleProfile e f)).act ((S.input E).includeBand v):H)⟫_ℂ := by
  have hcont : Continuous (fun x : Momentum => physicalPoint (X.fields.form i) E (e⁻¹ • x)) :=
    (actualPhysicalPoint_cont X i hE).comp (continuous_const.smul continuous_id)
  have hi := smear_integrable volume f hcont (fun x => physicalPoint_bound (X.fields.form i) hE (e⁻¹ • x))
  rw [ContinuousLinearMap.integral_apply hi]
  have hiv : Integrable (fun x => (f x • physicalPoint (X.fields.form i) E (e⁻¹ • x)) v) :=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp hi
  rw [← integral_inner hiv, X.fields.sample i _ (actualScaleProfile_compact e he f hf)]
  rw [actualScaleProfile_integral e he f]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element]

#print axioms XuGap.actualScaleProfile_apply
#print axioms XuGap.actualScaleProfile_compact
#print axioms XuGap.actualScaleProfile_integral
#print axioms XuGap.actualScaledPoint_sample
end XuGap
