import XuGap.PolarAction
import XuGap.MixedPolar

/-!
# The moving spinor weight of the mixed primitive

In this contraction the other undotted index follows the test vector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable (R : PointLorentz C B)

theorem HookFrame.direction_scale (A : HookFrame V) (s : V) (c : ℂ) (u d : WeylPair) :
    A.direction (c • s) u d = c • A.direction s u d := by
  rw [A.polar_direction,A.polar_direction]
  simp only [spinEval,map_smul]
  module

theorem PointLorentz.mixed {E : ℝ} (h : boostFactor E (1/2) • B.matrix g u = v)
    (t : WeylPair) :
    F.mixedPolar v (B.matrix g t) =
      boostFactor E (3/2) • R.act g (F.mixedPolar u t) := by
  have e : F.axialState (B.matrix g t,conj v) =
      boostFactor E (1/2) • R.act g (F.axialState (t,conj u)) := by
    rw [R.axial,scaled_column h]
    simp only [PointMultiplet.axialState,map_smul]
  rw [PointMultiplet.mixedPolar,PointMultiplet.mixedPolar,e,R.ray h,
    map_sub,map_smul,map_smul,map_smul,R.left,R.translate,HookFrame.direction_scale,
    scaled_column h,← h,map_smul,map_smul,LinearMap.smul_apply]
  have k := boostFactor_pow E (1/2) 3
  norm_num at k
  rw [← k]
  module

#print axioms XuGap.HookFrame.direction_scale
#print axioms XuGap.PointLorentz.mixed

end XuGap
