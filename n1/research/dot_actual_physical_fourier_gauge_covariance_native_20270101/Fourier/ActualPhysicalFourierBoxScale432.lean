import ActualPhysicalTorusCore432
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact measure normalization of the actual physical momentum
cube and the normalized unit-torus Fourier chart. The four
Jacobian factors occur once, not in the physical alias norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set MeasureTheory
open scoped BigOperators ENNReal

def actualUnitFourierBox432:Set Momentum:=Icc (fun _=>-1/2) (fun _=>1/2)
def actualUnitFourierHalfOpen432:Set Momentum:=
  {x|∀i:Fin 4,x i∈Ioc (-1/2:ℝ) (1/2)}

theorem actualUnitFourierHalfOpenMeasurable432:
    MeasurableSet actualUnitFourierHalfOpen432:=by
  rw [show actualUnitFourierHalfOpen432=Set.univ.pi (fun _:Fin 4=>Ioc (-1/2:ℝ) (1/2)) by
    ext x; simp [actualUnitFourierHalfOpen432]]
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ioc)

theorem actualUnitFourierHalfOpenIntegral432 (f:Momentum→ℂ):
    (∫ x in actualUnitFourierHalfOpen432,f x)=∫ x in actualUnitFourierBox432,f x:=by
  have hsub:actualUnitFourierHalfOpen432⊆actualUnitFourierBox432:=by
    intro x hx
    exact ⟨fun i=>(hx i).1.le,fun i=>(hx i).2⟩
  have hClosed:(volume:Measure Momentum) actualUnitFourierBox432=1:=by
    rw [actualUnitFourierBox432,Real.volume_Icc_pi]
    norm_num
  have hHalf:(volume:Measure Momentum) actualUnitFourierHalfOpen432=1:=by
    rw [show actualUnitFourierHalfOpen432=Set.univ.pi (fun _:Fin 4=>Ioc (-1/2:ℝ) (1/2)) by
      ext x; simp [actualUnitFourierHalfOpen432]]
    rw [Real.volume_pi_Ioc]
    norm_num
  have hZero:(volume:Measure Momentum) (actualUnitFourierBox432\actualUnitFourierHalfOpen432)=0:=by
    rw [measure_sdiff hsub actualUnitFourierHalfOpenMeasurable432.nullMeasurableSet (by rw [hHalf]; simp),
      hClosed,hHalf,tsub_self]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub
  have hAe:∀ᵐ x:Momentum ∂volume,x∉actualUnitFourierBox432\actualUnitFourierHalfOpen432:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hZero
  filter_upwards [hAe] with x hx h
  exact False.elim (hx h)

/-- True scalar dilation, on the actual four real momentum slots. -/
def actualPhysicalMomentumScaleHomeo432 (r:ℝ)(hr:r≠0):Momentum≃ₜ Momentum where
  toFun x:=r • x
  invFun x:=r⁻¹ • x
  left_inv x:=by change r⁻¹ • (r • x)=x; rw [smul_smul,inv_mul_cancel₀ hr,one_smul]
  right_inv x:=by change r • (r⁻¹ • x)=x; rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem actualPhysicalMomentumScalePreimage432:
    (fun x:Momentum=>(2*Real.pi:ℝ) • x) ⁻¹' physicalMomentumBox=actualUnitFourierBox432:=by
  ext x
  constructor
  · intro hx
    constructor
    · intro i
      have h: -Real.pi≤2*Real.pi*x i:=(hx i).1
      apply le_of_mul_le_mul_left _ (by positivity : 0<2*Real.pi)
      linarith
    · intro i
      have h:2*Real.pi*x i≤Real.pi:=(hx i).2
      apply le_of_mul_le_mul_left _ (by positivity : 0<2*Real.pi)
      linarith
  · intro hx i
    change -Real.pi≤(2*Real.pi)*x i ∧ (2*Real.pi)*x i≤Real.pi
    constructor <;> nlinarith [(hx.1 i),(hx.2 i),Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr (hx.1 i)) Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr (hx.2 i)) Real.pi_pos.le]

theorem actualPhysicalMomentumScaleIntegral432 (f:Momentum→ℂ):
    (∫ x in actualUnitFourierBox432,f ((2*Real.pi:ℝ) • x))=
      ((1/(2*Real.pi)^4:ℝ):ℂ)*∫ p in physicalMomentumBox,f p:=by
  let r:ℝ:=2*Real.pi
  have hr:0<r:=by dsimp [r]; positivity
  have h:= (actualPhysicalMomentumScaleHomeo432 r hr.ne').isClosedEmbedding.measurableEmbedding.setIntegral_map
    (μ:=volume) f physicalMomentumBox
  simp only [actualPhysicalMomentumScaleHomeo432] at h
  change (∫ p in physicalMomentumBox,f p ∂Measure.map (fun x:Momentum=>r • x) volume)=
    ∫ x in (fun x:Momentum=>r • x) ⁻¹' physicalMomentumBox,f (r • x) at h
  rw [Measure.map_addHaar_smul volume hr.ne',
    show Module.finrank ℝ Momentum=4 by simp [Momentum],
    abs_of_nonneg (inv_nonneg.mpr (by positivity)),
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),Complex.real_smul] at h
  rw [actualPhysicalMomentumScalePreimage432] at h
  simpa [r,one_div] using h.symm

/-- Physical reflection is measure-preserving on the same actual
closed cube (the Jacobian is one in four dimensions). -/
theorem actualPhysicalMomentumNegIntegral432 (f:Momentum→ℂ):
    (∫ x in physicalMomentumBox,f (-x))=∫ x in physicalMomentumBox,f x:=by
  have hr:(-1:ℝ)≠0:=by norm_num
  have h:=(actualPhysicalMomentumScaleHomeo432 (-1) hr).isClosedEmbedding.measurableEmbedding.setIntegral_map
    (μ:=volume) f physicalMomentumBox
  simp only [actualPhysicalMomentumScaleHomeo432] at h
  change (∫ p in physicalMomentumBox,f p ∂Measure.map (fun x:Momentum=>(-1:ℝ) • x) volume)=
    ∫ x in (fun x:Momentum=>(-1:ℝ) • x) ⁻¹' physicalMomentumBox,f ((-1:ℝ) • x) at h
  rw [Measure.map_addHaar_smul volume hr,show Module.finrank ℝ Momentum=4 by simp [Momentum]] at h
  norm_num at h
  have hPre:(-physicalMomentumBox)=physicalMomentumBox:=by
    ext x
    change (-x∈physicalMomentumBox)↔x∈physicalMomentumBox
    constructor
    · intro hx i
      have hi: -Real.pi≤-x i ∧ -x i≤Real.pi:=hx i
      exact ⟨by linarith [hi.2],by linarith [hi.1]⟩
    · intro hx i
      have hi:=hx i
      change -Real.pi≤-x i ∧ -x i≤Real.pi
      exact ⟨by linarith [hi.2],by linarith [hi.1]⟩
  rw [hPre] at h
  simpa using h.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalMomentumScaleIntegral432
#print axioms Step17Source.Occupied.Marked.actualPhysicalMomentumNegIntegral432
