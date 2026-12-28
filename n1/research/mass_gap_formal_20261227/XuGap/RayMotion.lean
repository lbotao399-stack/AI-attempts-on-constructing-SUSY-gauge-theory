import XuGap.PauliRay

/-!
# Differentiating the orbit of the actual compressed field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


theorem JointSpectrum.transport_left {Q : H →L[ℂ] H}
    (h : ∀ y, Commute Q (S.move y)) (A : H →L[ℂ] H) (x : Momentum) :
    S.transport x (Q*A) = Q * S.transport x A := by
  rw [S.transport_apply,S.transport_apply,← mul_assoc,(h x).symm.eq,
    mul_assoc Q,mul_assoc Q]

theorem JointSpectrum.transport_right {Q : H →L[ℂ] H}
    (h : ∀ y, Commute Q (S.move y)) (A : H →L[ℂ] H) (x : Momentum) :
    S.transport x (A*Q) = S.transport x A * Q := by
  simp only [S.transport_apply,mul_assoc,(h (-x)).eq]

theorem JointSpectrum.transport_translation {Q : H →L[ℂ] H}
    (h : ∀ y, Commute Q (S.move y)) (A : H →L[ℂ] H) (x : Momentum) :
    S.transport x (translationAction Q A) = translationAction Q (S.transport x A) := by
  simp only [translationAction,LinearMap.smul_apply,gradedAction_even,map_smul,map_sub,
    S.transport_left h,S.transport_right h]

theorem JointSpectrum.transport_charge {Q : H →L[ℂ] H}
    (h : ∀ y, Commute Q (S.move y)) (A : H →L[ℂ] H) (x : Momentum) :
    S.transport x (bandAct Q true A) = bandAct Q true (S.transport x A) := by
  change S.transport x (rotatedAction Q true A) = rotatedAction Q true (S.transport x A)
  simp only [rotatedAction,LinearMap.smul_apply,gradedAction_odd,map_smul,map_add,
    S.transport_left h,S.transport_right h]

theorem JointSpectrum.ray_move (e : ℝ) (u : WeylPair) (x : Momentum) :
    Commute (S.rayMoment e u) (S.move x) := by
  rw [← (S.read_ray e u).2]
  exact S.borel_commute (S.read_ray e u).1 (translationWave_bounded _)

theorem JointSpectrum.ray_derivative (e : ℝ) (u : WeylPair) (x : Momentum)
    {A : H →L[ℂ] H} (h : compressed (S.cut e) A = A) :
    HasLineDerivAt ℝ (fun y => S.transport y A)
      (S.transport x (translationAction (S.rayMoment e u) A)) x (spinRay u) := by
  have d : DirectionSymbol e ((1:ℝ) • spinRay u) (raySymbol e u) := by
    rw [one_smul]
    exact S.ray_direction e u
  have m : S.moving A e 1 = fun y => S.transport y A := by
    funext y
    rw [JointSpectrum.moving,one_smul,h]
  rw [S.transport_translation (S.ray_move e u)]
  simpa only [m,(S.read_ray e u).2] using d.derivative A S x

#print axioms XuGap.JointSpectrum.transport_left
#print axioms XuGap.JointSpectrum.transport_right
#print axioms XuGap.JointSpectrum.transport_translation
#print axioms XuGap.JointSpectrum.transport_charge
#print axioms XuGap.JointSpectrum.ray_move
#print axioms XuGap.JointSpectrum.ray_derivative

end XuGap
