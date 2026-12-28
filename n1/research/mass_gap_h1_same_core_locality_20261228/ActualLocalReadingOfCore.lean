import XuGap.ActualSmoothedEffectParity
import XuGap.ActualSmoothedLocalReading
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (grade : Grading T.resolution.smooth)

theorem actualGrade_core_formal (x y : T.resolution.smooth) :
    ⟪(grade.core x:H),(y:H)⟫_ℂ=⟪(x:H),(grade.core y:H)⟫_ℂ := by
  change ⟪grade.sign (x:H),(y:H)⟫_ℂ=⟪(x:H),grade.sign (y:H)⟫_ℂ
  rw [← grade.hermitian,ContinuousLinearMap.adjoint_inner_left,grade.hermitian]

theorem actualGrade_core_norm (x : T.resolution.smooth) : ‖grade.core x‖=‖x‖ := by
  have he : grade.core (grade.core x)=x := Subtype.ext (grade.involution x)
  have h : ⟪grade.core x,grade.core x⟫_ℂ=⟪x,x⟫_ℂ := by
    change ⟪(grade.core x:H),(grade.core x:H)⟫_ℂ=⟪(x:H),(x:H)⟫_ℂ
    rw [actualGrade_core_formal T grade,he]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),h,inner_self_eq_norm_sq])

theorem actualSmoothedEffect_grade_even (r t : ℝ) (hr : 0<r) (ht : 0<t)
    (f : TimeTest) (F G : Module.End ℂ T.resolution.smooth)
    (h : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (hF : EnergyRegular (actualN T) F) (hG : EnergyRegular (actualN T) G)
    (c : ℂ) (hc : c*c=1)
    (hcF : grade.core*F=c • (F*grade.core)) (hcG : grade.core*G=c • (G*grade.core))
    (hShift : ∀ y x, grade.core (T.translate y x)=T.translate y (grade.core x)) :
    Commute (actualSmoothedOperator T r
      ((actualFieldGraph T.resolution.smooth F G T.resolution.dense h).effect t) f hr) grade.core := by
  have hg := actualGrade_core_formal T grade
  apply actualSmoothedEffect_remote T r t hr ht f F G grade.core grade.core h hg hF hG c hc
  intro a ha
  refine ⟨grade.core,grade.core,hg,?_,?_,?_,hcF,hcG⟩
  · intro x
    exact congrArg Subtype.val (hShift _ x)
  · intro x
    exact congrArg Subtype.val (hShift _ x)
  · refine ⟨0,1,zero_le_one,fun x => ?_⟩
    rw [actualGrade_core_norm T grade,pow_zero,Module.End.one_apply,one_mul]

def actualLocalReadingOfCore (G : Superalgebra T.resolution.smooth)
    (hEnergy : G.P 0=actualEnergyGenerator T) (r t : ℝ) (hr : 0<r) (ht : 0<t)
    (f : TimeTest) (hf : ∀ q, conj (f q)=f q) (hfNorm : (∫ q,‖f q‖)=1)
    (F Fadj : Module.End ℂ T.resolution.smooth)
    (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(Fadj y:H)⟫_ℂ)
    (regF : EnergyRegular (actualN T) F) (regG : EnergyRegular (actualN T) Fadj)
    (c : ℂ) (hc : c*c=1)
    (hPar : grade.core*F=c • (F*grade.core)) (hParG : grade.core*Fadj=c • (Fadj*grade.core))
    (hShift : ∀ y x, grade.core (T.translate y x)=T.translate y (grade.core x)) :
    LocalReading G grade r (actualSlopeCost f) := by
  let A := (actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect t
  have hSym : ContinuousLinearMap.adjoint A=A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,FieldGraph.effect_symm]
  exact actualSmoothedLocalReading T G grade hEnergy r hr A f
    ((actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect_contract t)
    hSym hf hfNorm (actualSmoothedEffect_grade_even T grade r t hr ht f F Fadj hF regF regG c hc hPar hParG hShift)

#print axioms XuGap.actualGrade_core_formal
#print axioms XuGap.actualGrade_core_norm
#print axioms XuGap.actualSmoothedEffect_grade_even
#print axioms XuGap.actualLocalReadingOfCore
end XuGap
