import XuGap.MultipletRays

/-!
# Transporting the charge and translation derivations on the full cutoff
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

omit [CompleteSpace H] in
theorem JointSpectrum.move_symbol (S : JointSpectrum H) {f : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (x : Momentum) : Commute (S.move x) (S.read f) := by
  change S.read (translationWave (splitPosition x)) * S.read f =
      S.read f * S.read (translationWave (splitPosition x))
  rw [← S.mul (translationWave_bounded _) hf,← S.mul hf (translationWave_bounded _)]
  exact congrArg S.read (funext fun _ => mul_comm _ _)

omit [CompleteSpace H] in
theorem JointSpectrum.move_action {C : H →L[ℂ] H} (hc : ∀ y, Commute (S.move y) C)
    (x : Momentum) (Y : H →L[ℂ] H) :
    S.transport x (translationAction C Y) = translationAction C (S.transport x Y) ∧
    S.transport x (bandAct C true Y) = bandAct C true (S.transport x Y) := by
  have l : S.transport x (C * Y) = C * S.transport x Y := by
    rw [S.transport_apply,S.transport_apply,← mul_assoc,(hc x).eq,mul_assoc,mul_assoc,mul_assoc]
  have r : S.transport x (Y * C) = S.transport x Y * C := by
    rw [S.transport_apply,S.transport_apply,mul_assoc,mul_assoc,(hc (-x)).symm.eq,mul_assoc,mul_assoc]
  change _ ∧ S.transport x (rotatedAction C true Y) = rotatedAction C true (S.transport x Y)
  simp only [translationAction,rotatedAction,LinearMap.smul_apply,gradedAction_even,
    gradedAction_odd,map_smul,map_add,map_sub,l,r,and_self]

theorem ContinuumSector.move_charges (Z : ContinuumSector S L ι) (he : 0 ≤ E)
    (i : Fin 2) (x : Momentum) :
    Commute (S.move x) (Z.fields.susy.bandQ Z.energy i E) ∧
    Commute (S.move x) (Z.fields.susy.bandBar Z.energy i E) := by
  have h (v : H) : Z.energy.core he (S.move x v) = S.translate x (Z.energy.core he v) := by
    apply Subtype.ext
    exact congrArg (fun A : H →L[ℂ] H => A v) (S.U_cut (splitPosition x) E).symm.eq
  rw [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he,dif_pos he]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change (S.translate x (Z.fields.susy.Q i (Z.energy.core he v)) : H) =
      (Z.fields.susy.Q i (Z.energy.core he (S.move x v)) : H)
    rw [h,Z.charge]
  apply ContinuousLinearMap.ext
  intro v
  change (S.translate x (Z.fields.susy.bar i (Z.energy.core he v)) : H) =
    (Z.fields.susy.bar i (Z.energy.core he (S.move x v)) : H)
  rw [h,Z.chargeAdj]

theorem MultipletLabels.translate (he : 0 ≤ E) (x : Momentum) (v : V) :
    S.fullShift E x (a.read v E) = S.transport x (a.read v E) := by
  rw [S.fullShift_apply he,compressed,a.nested v le_rfl]

theorem MultipletLabels.ray_motion (he : 0 ≤ E) (u : WeylPair) (x : Momentum) (v : V) :
    HasLineDerivAt ℝ (fun y => S.fullShift E y (a.read v E))
      (S.fullShift E x (a.read (F.rightHook.direction v u (conj u)) E)) x (spinRay u) := by
  have h := (rayMultiplier_symbol E u).derivative (a.read v E) S x
  have k (y : Momentum) : S.moving (a.read v E) E 1 y = S.transport y (a.read v E) := by
    rw [JointSpectrum.moving,one_smul,compressed,a.nested v le_rfl]
  simp only [show S.moving (a.read v E) E 1 = fun y => S.transport y (a.read v E)
    from funext k] at h
  simp only [a.translate he]
  simp only [a.ray_derivative he,← S.ray_read,
    (JointSpectrum.move_action (S.move_symbol (rayMultiplier_symbol E u).1) x (a.read v E)).1]
  exact h

#print axioms XuGap.JointSpectrum.move_symbol
#print axioms XuGap.JointSpectrum.move_action
#print axioms XuGap.ContinuumSector.move_charges
#print axioms XuGap.MultipletLabels.translate
#print axioms XuGap.MultipletLabels.ray_motion

end XuGap
