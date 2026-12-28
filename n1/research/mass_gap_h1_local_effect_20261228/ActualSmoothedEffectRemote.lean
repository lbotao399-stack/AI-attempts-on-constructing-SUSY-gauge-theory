import XuGap.ActualGraphOrbit
import XuGap.ActualGraphEffectRemoteStable
import XuGap.ActualSmoothedOperator
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
theorem actualSmoothedEffect_remote (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (f : TimeTest) (X Xadj F G : Module.End ℂ S.resolution.smooth)
    (hX : ∀ u v : S.resolution.smooth, ⟪(X u:H),(v:H)⟫_ℂ = ⟪(u:H),(Xadj v:H)⟫_ℂ)
    (hF : ∀ u v : S.resolution.smooth, ⟪(F u:H),(v:H)⟫_ℂ = ⟪(u:H),(G v:H)⟫_ℂ)
    (hx : EnergyRegular (actualN S) X) (hy : EnergyRegular (actualN S) Xadj)
    (c : ℂ) (hc : c*c=1)
    (hlocal : ∀ q, f q ≠ 0 → ∃ F' G' : Module.End ℂ S.resolution.smooth,
      (∀ u v : S.resolution.smooth, ⟪(F' u:H),(v:H)⟫_ℂ = ⟪(u:H),(G' v:H)⟫_ℂ) ∧
      (∀ x : S.resolution.smooth, (F' (S.translate (-((q*r) • axis 0)) x):H) =
        S.move (-((q*r) • axis 0)) (F x:H)) ∧
      (∀ x : S.resolution.smooth, (F (S.translate ((q*r) • axis 0) x):H) =
        S.move ((q*r) • axis 0) (F' x:H)) ∧
      SmoothSmear (actualN S) F' ∧ F'*X = c • (X*F') ∧ F'*Xadj = c • (Xadj*F')) :
    Commute (actualSmoothedOperator S r
      ((actualFieldGraph S.resolution.smooth X Xadj S.resolution.dense hX).effect t) f hr) F := by
  apply actualSmoothedOperator_remote_commute S r _ f hr F G hF
  intro q hq
  obtain ⟨F',G',hfg,hback,hforward,hsmear,hcomm,hcomm'⟩ := hlocal q hq
  have hs := actualGraphEffect_remoteStable S.resolution.smooth (actualN S) X Xadj F' G'
    (actualPowerCore S) hx hy hX hfg hsmear c hc hcomm hcomm' t ht
  obtain ⟨_,_,_,_,_,hstable⟩ := hs
  exact actualGraphOrbit_stable S ((q*r) • axis 0) F G F' G' hF hfg hback hforward _ hstable

#print axioms XuGap.actualSmoothedEffect_remote
end XuGap
