import OsSpinTopology
import OsSpinForm
import OsSpinContinuous
import OsSpinExtend
import OsSpinCone
import OsSpinIntertwine
import OsSpinCovariance
import OsConeEnd

/-!
# The central full turn and spatial rotations on the original completion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem spin : SpinClaim := by
  intro L R M h S P U e r k
  letI := S.normed
  letI := S.inner
  letI := S.complete
  obtain ⟨W,j⟩ := extend_representation S.read S.dense k.rotate (spin_norm k e)
  have b := spin_heat k r W j
  refine ⟨W,⟨spin_strong k e W j,b,all_covariant r.1 b (spin_space k r W j)⟩,j,?_,
    spin_cone k S W j,?_⟩
  · intro A
    rw [vector,j,k.vacuum]
  · intro w
    rw [vector,j,k.turn,map_smul]

theorem spin_build : SpinBuildClaim := by
  intro L R D d b M a k
  obtain ⟨S,e,v,c,P,U,r⟩ := spacetime R D d b M a
  obtain ⟨W,w⟩ := spin e r k
  exact ⟨S,e,v,c,P,U,W,r,w⟩

#print axioms OsReflection.spin
#print axioms OsReflection.spin_build
end OsReflection
