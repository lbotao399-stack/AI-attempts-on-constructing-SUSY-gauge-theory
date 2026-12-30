import RchSpan
import OsFiniteEnd
import OsGlobalEnd
import TurEnd
import CteEnd

/-!
# A common quotient for spacetime, compact rotations and the one-parameter boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open OsReflection ConeRotation CommonTime
namespace RotationFamily
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open VirtualRotation Complex

theorem analytic : ConeAnalyticClaim := by
  intro L R h S c r b V g
  letI := S.normed
  letI := S.inner
  have incl : coneSpace S c ≤ stripSpace r V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,k,rfl⟩
    obtain ⟨F,d,e,u⟩ := g.1.2.2.2 (⟨w,k⟩ : ConeRotation.Index R c)
    have y := e 0 (by rw [abs_zero];exact div_pos b.radius (by norm_num))
    rw [ofReal_zero,vectors,b.start] at y
    exact ⟨F,d,y,u,normalized u⟩
  exact fun _ v => incl v

theorem common : JointClaim := by
  intro L R D g s M a k
  obtain ⟨S,x,v,w,P,U,e,-,-,t⟩ := CommonTime.build R D g s M a
  letI := S.normed
  letI := S.inner
  obtain ⟨W,h⟩ := OsReflection.spin x e k
  refine ⟨S,x,v,w,P,U,e,t,W,h,?_,fun c q => (cone e c q).2.1,?_⟩
  · intro _ _ μ _ n
    exact cone_finite μ x e h n
  intro c r b
  obtain ⟨V,i,j⟩ := boost x e b
  exact ⟨V,⟨i,analytic i⟩,fun _ a => j _ a.1⟩

#print axioms RotationFamily.analytic
#print axioms RotationFamily.common
end RotationFamily
