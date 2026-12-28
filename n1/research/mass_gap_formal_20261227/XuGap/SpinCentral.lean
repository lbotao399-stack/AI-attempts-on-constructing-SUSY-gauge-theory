import XuGap.PointOrbitWeights

/-!
# The central spin element supplies the grading and both charge signs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable (B) in
theorem SpinKinematics.negative_exists : ∃ g, B.matrix g = -1 :=
  B.full (-1) (by simp [unitSpin,spinUnit,Pi.single_apply])

variable (B) in
def SpinKinematics.central : Λ := B.negative_exists.choose

variable (B) in
theorem SpinKinematics.central_matrix : B.matrix B.central = -1 :=
  B.negative_exists.choose_spec

def SpinMultiplet.statistics : Prop :=
  ∀ v, A.act B.central v = v → C.HasParity false v

variable (p : A.tensorFields)

include p in
theorem SpinMultiplet.central_twice (v : V) : A.act B.central (A.act B.central v) = v := by
  have e : A.act (B.central * B.central) = A.act 1 :=
    A.factors p (by
      apply LinearMap.ext
      intro x
      simp [B.central_matrix,Module.End.mul_apply])
  rw [← Module.End.mul_apply,← map_mul,e,map_one,Module.End.one_apply]

include p in
theorem SpinMultiplet.central_commute (g : Λ) (v : V) :
    A.act g (A.act B.central v) = A.act B.central (A.act g v) := by
  have e : A.act (g*B.central) = A.act (B.central*g) :=
    A.factors p (by
      apply LinearMap.ext
      intro x
      simp [B.central_matrix,Module.End.mul_apply])
  rw [← Module.End.mul_apply,← map_mul,e,map_mul,Module.End.mul_apply]

theorem SpinMultiplet.central_left (x : WeylPair) (v : V) :
    A.act B.central (spinEval x F.Q v) = -spinEval x F.Q (A.act B.central v) := by
  rw [A.left,B.central_matrix]
  simp [spinEval,neg_add,add_comm]

theorem SpinMultiplet.central_right (x : WeylPair) (v : V) :
    A.act B.central (F.rightHook.q x v) = -F.rightHook.q x (A.act B.central v) := by
  rw [A.right,B.central_matrix]
  simp [HookFrame.q,spinEval,dottedMap,neg_add,add_comm]

theorem SpinMultiplet.central_translation (x y : WeylPair) (v : V) :
    A.act B.central (F.rightHook.direction v x y) =
      F.rightHook.direction (A.act B.central v) x y := by
  rw [A.derivative,B.central_matrix]
  simp [dottedMap]

include p in
theorem SpinMultiplet.even_rotate (k : A.statistics) (g : Λ) {v : V}
    (e : A.act B.central v = v) : C.HasParity false (A.act g v) := by
  apply k
  rw [← A.central_commute p,e]

#print axioms XuGap.SpinKinematics.negative_exists
#print axioms XuGap.SpinKinematics.central_matrix
#print axioms XuGap.SpinMultiplet.central_twice
#print axioms XuGap.SpinMultiplet.central_commute
#print axioms XuGap.SpinMultiplet.central_left
#print axioms XuGap.SpinMultiplet.central_right
#print axioms XuGap.SpinMultiplet.central_translation
#print axioms XuGap.SpinMultiplet.even_rotate

end XuGap
