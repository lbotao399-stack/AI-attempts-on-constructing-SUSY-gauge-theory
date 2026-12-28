import XuGap.MultipletBands
import XuGap.MovingDerivative

/-!
# The two mixed variations give the physical bispinor on both parities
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

def bandMomentum (S : JointSpectrum H) (E : ℝ) (i j : Fin 2) : H →L[ℂ] H :=
  let P := fun k => S.read (momentumSymbol k E)
  if i = j then
    if i = 0 then P 0 + P 3 else P 0 - P 3
  else if i = 0 then P 1 - Complex.I • P 2 else P 1 + Complex.I • P 2

theorem ContinuumSector.bispinor_on_cut (Z : ContinuumSector S L ι)
    (he : 0 ≤ E) (i j : Fin 2) (x : H) :
    (bispinor Z.fields.susy.P i j (Z.energy.core he x) : H) = bandMomentum S E i j x := by
  have h (k : Fin 4) : (Z.fields.susy.P k (Z.energy.core he x) : H) =
      S.read (momentumSymbol k E) x := (Z.generators k).full_cut he x
  unfold bispinor bandMomentum
  split_ifs <;> simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,h]

theorem ContinuumSector.mixed_on_cut (Z : ContinuumSector S L ι)
    (he : 0 ≤ E) (i j : Fin 2) :
    Z.fields.susy.bandQ Z.energy i E * Z.fields.susy.bandBar Z.energy j E +
    Z.fields.susy.bandBar Z.energy j E * Z.fields.susy.bandQ Z.energy i E =
    (2 : ℂ) • bandMomentum S E i j := by
  rw [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he,dif_pos he]
  apply ContinuousLinearMap.ext
  intro x
  rw [Z.fields.susy.cut_mixed,Z.bispinor_on_cut he,ContinuousLinearMap.smul_apply]

theorem MultipletLabels.derivative_part (he : 0 ≤ E) (i j : Fin 2) (p : Bool) (v : V) :
    a.part E p (F.deriv i j v) = translationAction (bandMomentum S E i j) (a.part E p v) := by
  let b := a.actions he
  have h := congrArg (b.part (!(!p))) (F.mixed i j v)
  rw [map_add,map_smul,b.bar,b.Q,b.Q,b.bar,Bool.not_not] at h
  change rotatedAction _ (!p) (rotatedAction _ p (b.part p v)) +
    rotatedAction _ (!p) (rotatedAction _ p (b.part p v)) = _ at h
  rw [rotatedAction_pair,add_comm,X.mixed_on_cut he,translationAction,LinearMap.smul_apply,
    gradedAction_scalar,smul_comm Complex.I] at h
  exact smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0) h.symm

theorem MultipletLabels.derivative (he : 0 ≤ E) (i j : Fin 2) (v : V) :
    a.read (F.deriv i j v) E = translationAction (bandMomentum S E i j) (a.read v E) := by
  rw [(a.actions he).split,(a.actions he).split,map_add]
  exact congrArg₂ (· + ·) (a.derivative_part he i j false v) (a.derivative_part he i j true v)

#print axioms XuGap.ContinuumSector.bispinor_on_cut
#print axioms XuGap.ContinuumSector.mixed_on_cut
#print axioms XuGap.MultipletLabels.derivative_part
#print axioms XuGap.MultipletLabels.derivative

end XuGap
