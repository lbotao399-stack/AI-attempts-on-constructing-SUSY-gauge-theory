import XuGap.ActualTranslationCommuteDerivative
import XuGap.ActualSmoothedEffectLocalCore
import XuGap.ActualSmoothedEffectParity
import XuGap.ActualShiftedPairAt
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)

omit [CompleteSpace H] in
theorem actualChargeSquare_commute (P : Fin 4 → Module.End ℂ S.resolution.smooth)
    (Q a b : Module.End ℂ S.resolution.smooth) (c : Fin 4 → ℂ)
    (hQ : Q*Q = ∑ j, c j • P j)
    (h : ∀ j, Commute (gradedAction (P j) false a) b) :
    Commute (gradedAction (Q*Q) false a) b := by
  have he : gradedAction (Q*Q) false a = ∑ j, c j • gradedAction (P j) false a := by
    rw [hQ,gradedAction_even,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [gradedAction_even,smul_mul_assoc,mul_smul_comm,smul_sub]
  rw [he]
  exact Commute.sum_left _ _ _ (fun j _ => (h j).smul_left (c j))

theorem actualSmoothedPair_eq18
    (r s t u : ℝ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (f g : TimeTest) (hf : ∀ a, conj (f a)=f a) (hg : ∀ b, conj (g b)=g b)
    (F G K L Γ Q : Module.End ℂ S.resolution.smooth)
    (hF : ∀ x z : S.resolution.smooth, ⟪(F x:H),(z:H)⟫_ℂ=⟪(x:H),(G z:H)⟫_ℂ)
    (hK : ∀ x z : S.resolution.smooth, ⟪(K x:H),(z:H)⟫_ℂ=⟪(x:H),(L z:H)⟫_ℂ)
    (regF : EnergyRegular (actualN S) F) (regG : EnergyRegular (actualN S) G)
    (regK : EnergyRegular (actualN S) K) (regL : EnergyRegular (actualN S) L)
    (q : OddChargeCore (actualN S) Γ Q)
    (cF cK : ℂ) (hcF : cF*cF=1) (hcK : cK*cK=1)
    (pF : Γ*F=cF • (F*Γ)) (pG : Γ*G=cF • (G*Γ))
    (pK : Γ*K=cK • (K*Γ)) (pL : Γ*L=cK • (L*Γ))
    (hΓShift : ∀ y x, Γ (S.translate y x)=S.translate y (Γ x))
    (P : Fin 4 → Module.End ℂ S.resolution.smooth)
    (hP : ∀ j, IsTranslationGenerator S j (P j))
    (c : Fin 4 → ℂ) (hQ : Q*Q=∑ j,c j • P j)
    (Z : ∀ b : ℝ, ActualShiftedPairAt S K L ((b*s) • axis 0))
    (hRemote : ∀ b : ℝ, g b ≠0 →
      ∃ (p : Bool) (d d' : ℂ) (Vadj : Module.End ℂ S.resolution.smooth),
        (Γ*(Z b).act=if p then -((Z b).act*Γ) else (Z b).act*Γ) ∧ d*d=1 ∧ d'*d'=1 ∧
        (∀ x z : S.resolution.smooth,
          ⟪(gradedAction Q p (Z b).act x:H),(z:H)⟫_ℂ=⟪(x:H),(Vadj z:H)⟫_ℂ) ∧
        (∀ a, f a ≠0 → ∃ W : ActualShiftedPairAt S (Z b).act (Z b).adj (-((a*r) • axis 0)),
          W.act*F=d • (F*W.act) ∧ W.act*G=d • (G*W.act)) ∧
        (∀ a, f a ≠0 → ∃ W : ActualShiftedPairAt S (gradedAction Q p (Z b).act) Vadj (-((a*r) • axis 0)),
          W.act*F=d' • (F*W.act) ∧ W.act*G=d' • (G*W.act)))
    (hNear : ∀ j : Fin 4, ∀ᶠ τ in 𝓝 (0:ℝ),
      ∀ a b : ℝ, f a ≠0 → g b ≠0 →
      ∃ (Y : ActualShiftedPairAt S F G ((τ • axis j)+((a*r) • axis 0)))
        (W : ActualShiftedPairAt S K L ((b*s) • axis 0)) (d : ℂ),
        d*d=1 ∧ W.act*Y.act=d • (Y.act*W.act) ∧ W.act*Y.adj=d • (Y.adj*W.act)) :
    let A := actualSmoothedOperator S r ((actualFieldGraph S.resolution.smooth F G S.resolution.dense hF).effect t) f hr
    let B := actualSmoothedOperator S s ((actualFieldGraph S.resolution.smooth K L S.resolution.dense hK).effect u) g hs
    gradedAction Q false A * gradedAction Q false B+
      gradedAction Q false B * gradedAction Q false A = 0 := by
  let EA := (actualFieldGraph S.resolution.smooth F G S.resolution.dense hF).effect t
  let EB := (actualFieldGraph S.resolution.smooth K L S.resolution.dense hK).effect u
  let A := actualSmoothedOperator S r EA f hr
  let B := actualSmoothedOperator S s EB g hs
  have hA := actualSmoothedEffect_hermitian S r t hr f hf F G hF
  have hAE := actualSmoothedEffect_even S r t hr ht f F G Γ Q hF q regF regG cF hcF pF pG hΓShift
  have hBE := actualSmoothedEffect_even S s u hs hu g K L Γ Q hK q regK regL cK hcK pK pL hΓShift
  have hBcore : LocalCore (actualShiftedFieldRoster S g (fun b => (Z b).act)) B :=
    actualSmoothedEffect_localCore S s u hs g K L (fun b => (Z b).act) (fun b => (Z b).adj)
      hK (fun b _ => (Z b).formal) (fun b _ => (Z b).forward) (fun b _ => (Z b).back)
  have hDeriv : Commute (gradedAction (Q*Q) false A) B := by
    apply actualChargeSquare_commute S P Q A B c hQ
    intro j
    have hBsym : ContinuousLinearMap.adjoint EB=EB := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right,FieldGraph.effect_symm]
    have hBar := S.average_hermitian s EB g hBsym hg
    apply actualTranslationCommute_derivative S j (P j) (hP j)
      (S.average r EA f) (S.average s EB g) A B (fun _ => rfl) (fun _ => rfl) hBar
    filter_upwards [hNear j] with τ hτ
    exact actualSmoothedPair_transport_local S (τ • axis j) r s t u ht f g F G K L hF hK hτ
  have hRem : RemoteSmears (actualN S) Γ Q A B := by
    refine ⟨⟨actualShiftedFieldRoster S g (fun b => (Z b).act),hBcore,?_⟩,hDeriv⟩
    intro Y hY
    obtain ⟨b,hbg,rfl⟩ := hY
    obtain ⟨p,d,d',Vadj,hPar,hd,hd',hVar,hRead,hVarRead⟩ := hRemote b hbg
    refine ⟨actualShiftedPair_smear S (Z b),?_,p,hPar,?_⟩
    · exact actualRemoteField_from_shifted S r t hr ht f F G (Z b).act (Z b).adj hF (Z b).formal
        regF regG d hd hRead
    · exact actualRemoteField_from_shifted S r t hr ht f F G (gradedAction Q p (Z b).act) Vadj
        hF hVar regF regG d' hd' hVarRead
  exact q.anti hA (actualSmoothedOperator_contraction S r EA f hr) hAE hBE hRem

#print axioms XuGap.actualChargeSquare_commute
#print axioms XuGap.actualSmoothedPair_eq18
end XuGap
