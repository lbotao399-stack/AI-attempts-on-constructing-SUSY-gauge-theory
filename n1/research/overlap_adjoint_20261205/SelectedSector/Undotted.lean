import SelectedSector.WordSpin

/-! The left intertwiner is redundant. Push a test *backwards* once,
use charge covariance there and detect the original label on the given
test. No surjectivity of a pushed-test catalogue is presumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1800000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable (N : Laws J Z.fields) (M : Motion Z)

include N in
theorem Laws.undotted (j : Fin 2) (p : Bool) (w : W) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    gradedDiff (Z.fields.susy.Q j) (Z.fields.smear (p,w) f).act p =
      (Z.fields.smear (!p,Q j w) f).act := by
  have h := N.tags.K.qIdentity j (p,w) f hf
  rw [N.tags.parity,N.tags.hq] at h
  exact h

include N in
theorem Laws.left_column (x : WeylPair) (p : Bool) (w : W) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    gradedDiff (Z.coreQ x) (Z.fields.smear (p,w) f).act p =
      (Z.fields.smear (!p,spinEval x Q w) f).act := by
  rw [ContinuumSector.coreQ,graded_sum,N.undotted _ _ _ _ hf,N.undotted _ _ _ _ hf,
    ←N.complex_read f hf,←N.complex_read f hf,←N.complex_read f hf]
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

variable [MeasurableSpace L] (B : SpinKinematics Z.action) (h : M.dotted B bar)

include N h in
theorem Motion.left_back (g : L) (x : WeylPair) (p : Bool) (w : W) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (v : S.resolution.smooth) :
    Z.action.transform g ((Z.fields.smear (!p,spinEval x Q w) f).act v) =
      (Z.fields.smear (!p,spinEval (B.matrix g x) Q (M.a g w))
        (actualShapePush (Z.action.position g) f)).act (Z.action.transform g v) := by
  have d := SpinKinematics.spin_covariant (M.charge N B h)
  have e := d g x ((Z.fields.smear (p,w) f).act v)
  rw [M.move g _ _ hf,graded_pass (N.left_column _ p _ _
    (actualPresectorShapePush_compact Z.action g f hf)),d,
    ←M.move g (p,w) f hf,graded_pass (N.left_column _ p w f hf)] at e
  apply Subtype.ext
  have e' := congrArg Subtype.val e
  simp only [LorentzAction.transform,Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul,add_left_inj] at e'
  exact e'.symm

include N h in
theorem Motion.left (g : L) (x : WeylPair) (w : W) :
    M.a g (spinEval x Q w) = spinEval (B.matrix g x) Q (M.a g w) := by
  apply sub_eq_zero.mp
  apply N.faithful.detect
  intro f p
  rw [map_sub,sub_eq_zero,N.tags.read,N.tags.read]
  apply LinearMap.ext
  intro v
  have hi : Function.Injective (Z.action.transform g⁻¹) := fun _ _ e =>
    Subtype.ext ((Z.action.motion g⁻¹).W.injective (congrArg Subtype.val e))
  apply hi
  have inv (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      (b : L →* Module.End ℂ Y) (y : Y) : b g⁻¹ (b g y) = y := by
    rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  have e := M.left_back N B h g⁻¹ (B.matrix g x) (!p) (M.a g w) f.val f.property.1 v
  rw [Bool.not_not,inv _ B.matrix,inv _ M.a] at e
  rw [M.move _ _ _ f.property.1,inv _ M.a,e]

#print axioms XuGap.SelectedSector.Laws.undotted
#print axioms XuGap.SelectedSector.Laws.left_column
#print axioms XuGap.SelectedSector.Motion.left_back
#print axioms XuGap.SelectedSector.Motion.left
end XuGap.SelectedSector
