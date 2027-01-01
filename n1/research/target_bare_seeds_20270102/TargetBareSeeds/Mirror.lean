import TargetBareSeeds.Witness
import TargetReconstruction.Periodic.EnergyWords

/-! The test sign for a reflected derivative is the sign of the reflected direction. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareDifferences (Axis Path)
open TargetReconstruction.Periodic
open TargetBareDifferences (rotateAxis reflected)
open scoped ComplexConjugate

def signedVector (a : Axis) : Space :=
  if a.2 then EuclideanSpace.single a.1 1 else -EuclideanSpace.single a.1 1

theorem vector_rule (a : Axis) (f : Test) (x : Space) :
    step a f x = fderiv ℝ f x (signedVector a) := by
  have v (i : Fin 4) : lower i f x = -fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl
  unfold signedVector step
  split
  · exact (congrArg Neg.neg (v a.1)).trans (neg_neg _)
  · rw [map_neg,v]

theorem reflected_vector (a : Axis) :
    mirror 3 (signedVector (rotateAxis reflected a)) = signedVector a := by
  rcases a with ⟨i,b⟩
  ext l
  by_cases t : i = 3
  · subst i
    cases b <;> simp [mirror_apply, signedVector, rotateAxis, reflected,
      PiLp.single_apply] <;> split <;> simp_all
  · cases b <;> by_cases q : l = 3 <;>
      simp [mirror_apply, signedVector, rotateAxis, reflected, t, q, Ne.symm t,
        PiLp.single_apply]

theorem test_mirror_step (a : Axis) (f : Test) :
    step (rotateAxis reflected a) (mirrorT 3 f) = mirrorT 3 (step a f) := by
  ext x
  rw [mirrorT_apply,vector_rule,vector_rule]
  have v := (f.differentiable (mirror 3 x)).hasFDerivAt.comp x (mirror 3).hasFDerivAt
  have z := (Complex.conjCLE.hasFDerivAt (x := f (mirror 3 x))).comp x v
  change HasFDerivAt (⇑(mirrorT 3 f)) _ x at z
  rw [z.fderiv]
  change conj (fderiv ℝ f (mirror 3 x) (mirror 3 (signedVector (rotateAxis reflected a)))) = _
  rw [reflected_vector]

theorem test_mirror (s : Path) (f : Test) :
    applyTests (reverseAxes s) (mirrorT 3 f) = mirrorT 3 (applyTests s f) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    change applyTests (reverseAxes s) (step (rotateAxis reflected a) (mirrorT 3 f)) = _
    rw [test_mirror_step,ih]; rfl

end
end TargetBareSeeds

#print axioms TargetBareSeeds.signedVector
#print axioms TargetBareSeeds.vector_rule
#print axioms TargetBareSeeds.reflected_vector
#print axioms TargetBareSeeds.test_mirror_step
#print axioms TargetBareSeeds.test_mirror
