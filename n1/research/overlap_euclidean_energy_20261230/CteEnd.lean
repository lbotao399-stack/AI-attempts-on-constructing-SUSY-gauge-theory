import CteBare
import CteBuildClaim
import CteWordEnd
import OsConeEnd
import BcrEnd

/-!
# The common construction on the completed positive-word quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

theorem build : BuildClaim := by
  intro L R D d b M z
  obtain ⟨S,k,n,g,P,U,u⟩ := spacetime R D d b M z
  letI := S.normed
  letI := S.inner
  letI := S.complete
  refine ⟨S,k,n,g,P,U,u,fun _ _ => translations_unique u,fun c h => (cone u c h).1,?_⟩
  intro a
  have sm : vector S (empty R) ∈ (representation u.1 a).smooth := by
    change ContDiff ℝ ∞ (fun x => U x (vector S (empty R)))
    rw [show (fun x => U x (vector S (empty R))) = fun _ => vector S (empty R) from
      funext u.2.1]
    exact contDiff_const
  refine ⟨⟨_,sm⟩,rfl,spectrum u.1 a,?_⟩
  intro f
  let T := theory (V := representation u.1 a) ⟨_,sm⟩ f
  exact words (T := T) D.four S k n P U u (LinearIsometryEquiv.refl ℂ S.H) rfl (fun _ _ => rfl)

#print axioms CommonTime.build
end CommonTime
