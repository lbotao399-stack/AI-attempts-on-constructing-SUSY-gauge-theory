import XuGap.ActualWardRoster
import XuGap.ActualShiftedSmoothPairAt
import XuGap.ActualSmoothedPairEq18
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (grade : Grading T.resolution.smooth)
variable {r K : ℝ} (A B : LocalReading G grade r K) (z : ℂ)
theorem actualWardPair_ofSmoothedSupport_weakVariation
    (hP : ∀ j, IsTranslationGenerator T j (G.P j))
    (s t u : ℝ) (hs : 0 < s) (ht : 0 < t) (_hu : 0 < u)
    (f g : TimeTest) (hg : ∀ b, conj (g b)=g b)
    (F Fadj J Jadj : Module.End ℂ T.resolution.smooth)
    (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(Fadj y:H)⟫_ℂ)
    (hJ : ∀ x y : T.resolution.smooth, ⟪(J x:H),(y:H)⟫_ℂ=⟪(x:H),(Jadj y:H)⟫_ℂ)
    (regF : EnergyRegular (actualN T) F) (regG : EnergyRegular (actualN T) Fadj)
    (hA : A.op=T.average s ((actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect t) f)
    (hB : B.op=T.average s ((actualFieldGraph T.resolution.smooth J Jadj T.resolution.dense hJ).effect u) g)
    (Z : ∀ b : ℝ, ActualShiftedPairAt T J Jadj ((b*s) • axis 0))
    (hRemote : ∀ b : ℝ, g b ≠0 →
      ∃ (p : Bool) (d d' : ℂ) (Vadj : Module.End ℂ T.resolution.smooth),
        (grade.core*(Z b).act=if p then -((Z b).act*grade.core) else (Z b).act*grade.core) ∧ d*d=1 ∧ d'*d'=1 ∧
        (∀ x y : T.resolution.smooth,
          ⟪(gradedAction (G.spin z) p (Z b).act x:H),(y:H)⟫_ℂ=⟪(x:H),(Vadj y:H)⟫_ℂ) ∧
        (∀ a, f a ≠0 → ∃ W : ActualShiftedPairAt T (Z b).act (Z b).adj (-((a*s) • axis 0)),
          W.act*F=d • (F*W.act) ∧ W.act*Fadj=d • (Fadj*W.act)) ∧
        (∀ a, f a ≠0 → ∃ W : ActualShiftedSmoothPairAt T (gradedAction (G.spin z) p (Z b).act) Vadj (-((a*s) • axis 0)),
          W.act*F=d' • (F*W.act) ∧ W.act*Fadj=d' • (Fadj*W.act)))
    (hNear : ∀ j : Fin 4, ∀ᶠ τ in 𝓝 (0:ℝ),
      ∀ a b : ℝ, f a ≠0 → g b ≠0 →
      ∃ (Y : ActualShiftedPairAt T F Fadj ((τ • axis j)+((a*s) • axis 0)))
        (W : ActualShiftedPairAt T J Jadj ((b*s) • axis 0)) (d : ℂ),
        d*d=1 ∧ W.act*Y.act=d • (Y.act*W.act) ∧ W.act*Y.adj=d • (Y.adj*W.act)) :
    WardPair A B z := by
  let EA := (actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect t
  let EB := (actualFieldGraph T.resolution.smooth J Jadj T.resolution.dense hJ).effect u
  have hActA : A.act=actualSmoothedOperator T s EA f hs := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((A.agrees v).symm.trans (congrArg (fun C : H →L[ℂ] H => C v) hA))
  have hActB : B.act=actualSmoothedOperator T s EB g hs := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((B.agrees v).symm.trans (congrArg (fun C : H →L[ℂ] H => C v) hB))
  have hBcore : LocalCore (actualShiftedFieldRoster T g (fun b => (Z b).act)) B.act := by
    rw [hActB]
    exact actualSmoothedEffect_localCore T s u hs g J Jadj (fun b => (Z b).act) (fun b => (Z b).adj)
      hJ (fun b _ => (Z b).formal) (fun b _ => (Z b).forward) (fun b _ => (Z b).back)
  apply actualWardPair_localRoster T G grade A B z s g Z hBcore
  · intro b hb
    obtain ⟨p,d,d',Vadj,hPar,hd,hd',hVar,hRead,hVarRead⟩ := hRemote b hb
    refine ⟨p,hPar,?_,?_⟩
    · rw [hActA]
      exact actualRemoteField_from_shifted T s t hs ht f F Fadj (Z b).act (Z b).adj hF (Z b).formal
        regF regG d hd hRead
    · rw [hActA]
      exact actualRemoteField_from_shiftedSmooth T s t hs ht f F Fadj (gradedAction (G.spin z) p (Z b).act)
        Vadj hF hVar regF regG d' hd' hVarRead
  · have hDeriv (j : Fin 4) : Commute (gradedAction (G.P j) false A.act) B.act := by
      rw [hActA,hActB]
      have hBsym : ContinuousLinearMap.adjoint EB=EB := by
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        rw [ContinuousLinearMap.adjoint_inner_right,FieldGraph.effect_symm]
      have hBar := T.average_hermitian s EB g hBsym hg
      apply actualTranslationCommute_derivative T j (G.P j) (hP j)
        (T.average s EA f) (T.average s EB g) _ _ (fun _ => rfl) (fun _ => rfl) hBar
      filter_upwards [hNear j] with τ hτ
      exact actualSmoothedPair_transport_local T (τ • axis j) s s t u ht f g F Fadj J Jadj hF hJ hτ
    have hlin : ∀ X Y : Module.End ℂ T.resolution.smooth,
        gradedAction (X+Y) false A.act=gradedAction X false A.act+gradedAction Y false A.act := by
      intro X Y
      simp only [gradedAction_even,add_mul,mul_add]
      abel
    have hsub : ∀ X Y : Module.End ℂ T.resolution.smooth,
        gradedAction (X-Y) false A.act=gradedAction X false A.act-gradedAction Y false A.act := by
      intro X Y
      simp only [gradedAction_even,sub_mul,mul_sub]
      abel
    have hscale : ∀ c : ℂ, ∀ X : Module.End ℂ T.resolution.smooth,
        gradedAction (c • X) false A.act=c • gradedAction X false A.act := by
      intro c X
      exact gradedAction_scalar X A.act false c
    change Commute (gradedAction (G.spinP z) false A.act) B.act
    change Commute (gradedAction ((G.P 0+G.P 3) + conj z • (G.P 1-Complex.I • G.P 2)
      + z • (G.P 1+Complex.I • G.P 2) + (z*conj z) • (G.P 0-G.P 3)) false A.act) B.act
    simp only [hlin,hsub,hscale]
    exact ((((hDeriv 0).add_left (hDeriv 3)).add_left (((hDeriv 1).sub_left
      ((hDeriv 2).smul_left Complex.I)).smul_left (conj z))).add_left (((hDeriv 1).add_left
      ((hDeriv 2).smul_left Complex.I)).smul_left z)).add_left
      (((hDeriv 0).sub_left (hDeriv 3)).smul_left (z*conj z))
#print axioms XuGap.actualWardPair_ofSmoothedSupport_weakVariation
end XuGap
