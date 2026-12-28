import XuGap.ActualGeneratorWeak
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (j : Fin 4) (P : Module.End ℂ S.resolution.smooth)
    (hP : IsTranslationGenerator S j P)
variable (A B : H →L[ℂ] H) (a b : Module.End ℂ S.resolution.smooth)
    (ha : ∀ x : S.resolution.smooth, A x=a x) (hb : ∀ x : S.resolution.smooth, B x=b x)
    (hB : ∀ x y : H, ⟪B x,y⟫_ℂ=⟪x,B y⟫_ℂ)
include hP ha hb hB in
theorem actualTranslationCommute_derivative
    (hopen : ∀ᶠ t in 𝓝 (0:ℝ), Commute (S.transport (t • axis j) A) B) :
    Commute (gradedAction P false a) b := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro u
  rw [inner_sub_right,sub_eq_zero]
  change ⟪(u:H),(gradedAction P false a (b x):H)⟫_ℂ =
    ⟪(u:H),(b (gradedAction P false a x):H)⟫_ℂ
  rw [← hb,← hB,hb]
  have h1 := actualGenerator_weak_diff S j P hP A a ha u (b x)
  have h2 := actualGenerator_weak_diff S j P hP A a ha (b u) x
  have he : (fun s : ℝ => ⟪(u:H),S.transport (s • axis j) A (b x)⟫_ℂ)
      =ᶠ[𝓝 0] (fun s : ℝ => ⟪(b u:H),S.transport (s • axis j) A x⟫_ℂ) := by
    filter_upwards [hopen] with s hs
    rw [← hb,← ContinuousLinearMap.mul_apply,hs.eq,ContinuousLinearMap.mul_apply,← hB,hb]
  have hEq := (h1.congr_of_eventuallyEq he.symm).unique h2
  exact mul_left_cancel₀ Complex.I_ne_zero hEq

#print axioms XuGap.actualTranslationCommute_derivative
end XuGap
