import XuGap.ActualShiftedSmoothCore
import XuGap.ActualSmoothedEffectRemote
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure ActualShiftedSmoothPairAt (T : JointSpectrum H) (F G : Module.End ℂ T.resolution.smooth)
    (y : Momentum) where
  act : Module.End ℂ T.resolution.smooth
  adj : Module.End ℂ T.resolution.smooth
  formal : ∀ x z : T.resolution.smooth, ⟪(act x:H),(z:H)⟫_ℂ=⟪(x:H),(adj z:H)⟫_ℂ
  forward : ∀ x : T.resolution.smooth, (act (T.translate y x):H)=T.move y (F x:H)
  back : ∀ x : T.resolution.smooth, (F (T.translate (-y) x):H)=T.move (-y) (act x:H)
  smooth : SmoothSmear (actualN T) act

variable (T : JointSpectrum H)
def actualShiftedSmoothPairOfCore (F G : Module.End ℂ T.resolution.smooth)
    (h : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (smear : SmoothSmear (actualN T) F) (y : Momentum) :
    ActualShiftedSmoothPairAt T F G y where
  act := T.shiftCore y F
  adj := T.shiftCore y G
  formal := actualShiftCore_formal T F G h y
  forward := actualShiftCore_forward T F y
  back := actualShiftCore_back T F y
  smooth := actualShiftCore_smear T F smear y

theorem actualRemoteField_from_shiftedSmooth (r t : ℝ) (hr : 0<r) (ht : 0<t)
    (f : TimeTest) (F G K L : Module.End ℂ T.resolution.smooth)
    (hF : ∀ x z : T.resolution.smooth, ⟪(F x:H),(z:H)⟫_ℂ=⟪(x:H),(G z:H)⟫_ℂ)
    (hK : ∀ x z : T.resolution.smooth, ⟪(K x:H),(z:H)⟫_ℂ=⟪(x:H),(L z:H)⟫_ℂ)
    (regF : EnergyRegular (actualN T) F) (regG : EnergyRegular (actualN T) G)
    (c : ℂ) (hc : c*c=1)
    (hSource : ∀ a, f a ≠0 → ∃ Z : ActualShiftedSmoothPairAt T K L (-((a*r) • axis 0)),
      Z.act*F=c • (F*Z.act) ∧ Z.act*G=c • (G*Z.act)) :
    Commute (actualSmoothedOperator T r ((actualFieldGraph T.resolution.smooth F G
      T.resolution.dense hF).effect t) f hr) K := by
  apply actualSmoothedEffect_remote T r t hr ht f F G K L hF hK regF regG c hc
  intro a ha
  obtain ⟨Z,h1,h2⟩ := hSource a ha
  exact ⟨Z.act,Z.adj,Z.formal,Z.forward,by simpa only [neg_neg] using Z.back,Z.smooth,h1,h2⟩

#print axioms XuGap.actualShiftedSmoothPairOfCore
#print axioms XuGap.actualRemoteField_from_shiftedSmooth
end XuGap
