import XuGap.ActualSmoothedEffectRemote
import XuGap.GraphLocality
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
theorem actualSmoothedEffect_hermitian (r t : ℝ) (hr : 0 < r)
    (f : TimeTest) (hf : ∀ q, conj (f q)=f q)
    (F G : Module.End ℂ S.resolution.smooth)
    (h : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ) :
    HermitianCore (actualSmoothedOperator S r
      ((actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t) f hr) := by
  let R := actualFieldGraph S.resolution.smooth F G S.resolution.dense h
  have hsym : ContinuousLinearMap.adjoint (R.effect t)=R.effect t := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right,R.effect_symm]
  intro x y
  exact S.average_hermitian r _ f hsym hf x y

theorem actualSmoothedEffect_even (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (f : TimeTest) (F G Γ Q : Module.End ℂ S.resolution.smooth)
    (h : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (q : OddChargeCore (actualN S) Γ Q)
    (hF : EnergyRegular (actualN S) F) (hG : EnergyRegular (actualN S) G)
    (c : ℂ) (hc : c*c=1) (hcF : Γ*F=c • (F*Γ)) (hcG : Γ*G=c • (G*Γ))
    (hShift : ∀ y x, Γ (S.translate y x)=S.translate y (Γ x)) :
    Commute Γ (actualSmoothedOperator S r
      ((actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t) f hr) := by
  have hg : ∀ x y : S.resolution.smooth, ⟪(Γ x:H),(y:H)⟫_ℂ=⟪(x:H),(Γ y:H)⟫_ℂ :=
    q.parity
  apply Commute.symm
  apply actualSmoothedEffect_remote S r t hr ht f F G Γ Γ h hg hF hG c hc
  intro a ha
  refine ⟨Γ,Γ,hg,?_,?_,?_,hcF,hcG⟩
  · intro x
    exact congrArg Subtype.val (hShift _ x)
  · intro x
    exact congrArg Subtype.val (hShift _ x)
  · refine ⟨0,1,zero_le_one,fun x => ?_⟩
    rw [q.isometry,pow_zero,Module.End.one_apply,one_mul]

#print axioms XuGap.actualSmoothedEffect_hermitian
#print axioms XuGap.actualSmoothedEffect_even
end XuGap
