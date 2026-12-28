import XuGap.ActualGraphEffectOrbit
import XuGap.ActualAveragePairCommute
import XuGap.ActualSmoothedEffectRemote
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure ActualShiftedPairAt (S : JointSpectrum H) (F G : Module.End ℂ S.resolution.smooth)
    (y : Momentum) where
  act : Module.End ℂ S.resolution.smooth
  adj : Module.End ℂ S.resolution.smooth
  formal : ∀ x z : S.resolution.smooth, ⟪(act x:H),(z:H)⟫_ℂ=⟪(x:H),(adj z:H)⟫_ℂ
  forward : ∀ x : S.resolution.smooth, (act (S.translate y x):H)=S.move y (F x:H)
  back : ∀ x : S.resolution.smooth, (F (S.translate (-y) x):H)=S.move (-y) (act x:H)
  regular : EnergyRegular (actualN S) act
  adjRegular : EnergyRegular (actualN S) adj

variable (S : JointSpectrum H)
theorem actualShiftedPair_smear {F G : Module.End ℂ S.resolution.smooth} {y : Momentum}
    (R : ActualShiftedPairAt S F G y) : SmoothSmear (actualN S) R.act := by
  obtain ⟨C,hC,h⟩ := R.regular 0
  exact ⟨1,C,hC,fun x => by simpa only [pow_zero,Module.End.one_apply,pow_one] using h x⟩

theorem actualSmoothedPair_transport_local (y : Momentum) (r s t u : ℝ) (ht : 0 < t)
    (f g : TimeTest) (F G K L : Module.End ℂ S.resolution.smooth)
    (hF : ∀ x z : S.resolution.smooth, ⟪(F x:H),(z:H)⟫_ℂ=⟪(x:H),(G z:H)⟫_ℂ)
    (hK : ∀ x z : S.resolution.smooth, ⟪(K x:H),(z:H)⟫_ℂ=⟪(x:H),(L z:H)⟫_ℂ)
    (hSource : ∀ a b : ℝ, f a ≠0 → g b ≠0 →
      ∃ (Y : ActualShiftedPairAt S F G (y+((a*r) • axis 0)))
        (Z : ActualShiftedPairAt S K L ((b*s) • axis 0)) (c : ℂ),
        c*c=1 ∧ Z.act*Y.act=c • (Y.act*Z.act) ∧ Z.act*Y.adj=c • (Y.adj*Z.act)) :
    Commute (S.transport y (S.average r ((actualFieldGraph S.resolution.smooth F G
      S.resolution.dense hF).effect t) f))
      (S.average s ((actualFieldGraph S.resolution.smooth K L S.resolution.dense hK).effect u) g) := by
  apply actualAverageTransport_commute
  intro a b ha hb
  obtain ⟨Y,Z,c,hc,h1,h2⟩ := hSource a b ha hb
  have hy := actualGraphEffect_orbit S (y+((a*r) • axis 0)) F G Y.act Y.adj hF Y.formal Y.forward Y.back t
  have hz := actualGraphEffect_orbit S ((b*s) • axis 0) K L Z.act Z.adj hK Z.formal Z.forward Z.back u
  change Commute (S.transport (y+((a*r) • axis 0)) _) (S.transport ((b*s) • axis 0) _)
  rw [← hy,← hz]
  exact actualEffects_pair_commute S Y.act Y.adj Z.act Z.adj Y.formal Z.formal
    Y.regular Y.adjRegular (actualShiftedPair_smear S Z) c hc h1 h2 t u ht

theorem actualRemoteField_from_shifted (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (f : TimeTest) (F G K L : Module.End ℂ S.resolution.smooth)
    (hF : ∀ x z : S.resolution.smooth, ⟪(F x:H),(z:H)⟫_ℂ=⟪(x:H),(G z:H)⟫_ℂ)
    (hK : ∀ x z : S.resolution.smooth, ⟪(K x:H),(z:H)⟫_ℂ=⟪(x:H),(L z:H)⟫_ℂ)
    (regF : EnergyRegular (actualN S) F) (regG : EnergyRegular (actualN S) G)
    (c : ℂ) (hc : c*c=1)
    (hSource : ∀ a, f a ≠0 → ∃ Z : ActualShiftedPairAt S K L (-((a*r) • axis 0)),
      Z.act*F=c • (F*Z.act) ∧ Z.act*G=c • (G*Z.act)) :
    Commute (actualSmoothedOperator S r ((actualFieldGraph S.resolution.smooth F G
      S.resolution.dense hF).effect t) f hr) K := by
  apply actualSmoothedEffect_remote S r t hr ht f F G K L hF hK regF regG c hc
  intro a ha
  obtain ⟨Z,h1,h2⟩ := hSource a ha
  exact ⟨Z.act,Z.adj,Z.formal,Z.forward,by simpa only [neg_neg] using Z.back,
    actualShiftedPair_smear S Z,h1,h2⟩

#print axioms XuGap.actualShiftedPair_smear
#print axioms XuGap.actualSmoothedPair_transport_local
#print axioms XuGap.actualRemoteField_from_shifted
end XuGap
