import XuGap.AverageOperator
import XuGap.ActualSpectralPowerCore
import XuGap.ActualGraphEffectRemoteStable
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)

theorem actualAverageTransport_apply (y : Momentum) (r : ℝ) (A : H →L[ℂ] H)
    (f : TimeTest) (x : H) :
    S.transport y (S.average r A f) x =
      ∫ t, f t • S.transport (y+((t*r) • axis 0)) A x := by
  change S.move y (S.average r A f (S.move (-y) x)) = _
  rw [S.average_apply,← (S.move y).integral_comp_comm (S.average_int r A f (S.move (-y) x))]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul,S.transport_add]
  rfl

theorem actualAverageTransport_commute (y : Momentum) (r s : ℝ) (A B : H →L[ℂ] H)
    (f g : TimeTest)
    (h : ∀ (t u : ℝ), f t ≠0 → g u ≠0 →
      Commute (S.transport (y+((t*r) • axis 0)) A) (S.timeOrbit s B u)) :
    Commute (S.transport y (S.average r A f)) (S.average s B g) := by
  have hs (t : ℝ) (ht : f t ≠0) :
      Commute (S.transport (y+((t*r) • axis 0)) A) (S.average s B g) := by
    let W := S.transport (y+((t*r) • axis 0)) A
    apply ContinuousLinearMap.ext
    intro x
    change W (S.average s B g x)=S.average s B g (W x)
    rw [S.average_apply,S.average_apply,← W.integral_comp_comm (S.average_int s B g x)]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : g u=0
    · simp [hu]
    · rw [map_smul]
      exact congrArg (g u • ·) (DFunLike.congr_fun (h t u ht hu).eq x)
  apply ContinuousLinearMap.ext
  intro x
  change S.transport y (S.average r A f) (S.average s B g x) =
    S.average s B g (S.transport y (S.average r A f) x)
  rw [actualAverageTransport_apply,actualAverageTransport_apply]
  have hi : Integrable (fun t => f t • S.transport (y+((t*r) • axis 0)) A x) := by
    have he (t : ℝ) : f t • S.transport (y+((t*r) • axis 0)) A x =
      S.move y (f t • S.timeOrbit r A t (S.move (-y) x)) := by
      rw [S.transport_add,map_smul]
      rfl
    simp_rw [he]
    exact (S.move y).integrable_comp (S.average_int r A f (S.move (-y) x))
  rw [← (S.average s B g).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : f t=0
  · simp [ht]
  · rw [map_smul]
    exact congrArg (f t • ·) (DFunLike.congr_fun (hs t ht).eq x)

theorem actualEffects_pair_commute (F G K L : Module.End ℂ S.resolution.smooth)
    (hF : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (hK : ∀ x y : S.resolution.smooth, ⟪(K x:H),(y:H)⟫_ℂ=⟪(x:H),(L y:H)⟫_ℂ)
    (eF : EnergyRegular (actualN S) F) (eG : EnergyRegular (actualN S) G)
    (hKsm : SmoothSmear (actualN S) K)
    (c : ℂ) (hc : c*c=1) (hcF : K*F=c • (F*K)) (hcG : K*G=c • (G*K))
    (t u : ℝ) (ht : 0 < t) :
    Commute ((actualFieldGraph S.resolution.smooth F G S.resolution.dense hF).effect t)
      ((actualFieldGraph S.resolution.smooth K L S.resolution.dense hK).effect u) := by
  let Q := actualFieldGraph S.resolution.smooth K L S.resolution.dense hK
  let W := actualFieldGraph S.resolution.smooth F G S.resolution.dense hF
  let A := W.effect t
  obtain ⟨_,_,_,_,_,h⟩ := actualGraphEffect_remoteStable S.resolution.smooth (actualN S) F G K L
    (actualPowerCore S) eF eG hF hK hKsm c hc hcF hcG t ht
  have ha : ContinuousLinearMap.adjoint A=A := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,W.effect_symm]
  have h' : Q.Stable (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint A) := by
    rw [ha]; exact h
  apply ContinuousLinearMap.ext
  intro x
  exact (Q.local_blocks u h h' x).1.symm

#print axioms XuGap.actualAverageTransport_apply
#print axioms XuGap.actualAverageTransport_commute
#print axioms XuGap.actualEffects_pair_commute
end XuGap
