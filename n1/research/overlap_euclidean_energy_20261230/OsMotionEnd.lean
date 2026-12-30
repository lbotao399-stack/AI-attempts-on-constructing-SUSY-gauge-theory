import OsStrong
import OsUnitary
import OsBuild
import OsAdjoint
import OsEncoded
import OsReconstruct

/-!
# Spatial unitaries and positive-time semigroup of the reconstructed space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem action : ActionClaim := by
  intro L R h M r S a
  letI := S.normed
  letI := S.inner
  letI := S.complete
  have d := S.dense
  have j : ∀ u v, ⟪S.read (atom u),S.read (atom v)⟫_ℂ = kernel R h u v := a.2.1
  obtain ⟨U,P,k,n,u,p⟩ := operators r d a.1
  obtain ⟨V,v⟩ := unitary d k u
  have e := adjoint r d j p
  refine ⟨along M,later M,V,P,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,p,?_,?_,?_,?_,?_,
    fun t => ⟨n t,e t,positive_time d p e t⟩,?_,?_,?_⟩
  · intro x w
    exact (v x _).trans (u x w)
  · intro z
    rw [v,unit_space d u]
    rfl
  · intro x y z
    rw [v,v,v,add_space d u]
    rfl
  · intro z
    rw [unit_time d p]
    rfl
  · intro t s z
    rw [add_time d p]
    rfl
  · intro x t z
    rw [v,v]
    change ((U x).comp (P t)) z = ((P t).comp (U x)) z
    rw [commute d u p]
  · intro z
    refine ⟨?_,strong_time r d j n p z⟩
    simp only [v]
    exact strong_space r d j k u z
  · intro x
    exact (v x _).trans (u x (empty R))
  · intro t
    exact p t (empty R)

theorem motion : MotionClaim := by
  intro L R D b M r
  obtain ⟨S,a,n⟩ := reconstruct R D b
  exact ⟨S,a,n,action M r S a⟩

#print axioms OsReflection.action
#print axioms OsReflection.motion
end OsReflection
